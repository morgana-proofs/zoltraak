#!/usr/bin/env python3
"""Run one benchmark command with Linux RSS, CPU and swap accounting."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import signal
import threading
import time


def memory_snapshot():
    mem = {k: int(v.split()[0]) for k, v in
           (line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
           if v.strip() and v.split()[0].isdigit()}
    vm = dict(line.split() for line in Path('/proc/vmstat').read_text().splitlines())
    return {'total_kib': mem['MemTotal'], 'swap_total_kib': mem['SwapTotal'], 'available_kib': mem['MemAvailable'], 'swap_used_kib': mem['SwapTotal']-mem['SwapFree'],
            'swap_in_pages': int(vm['pswpin']), 'swap_out_pages': int(vm['pswpout'])}


def run_monitored(command, *, cwd=None, env=None, stdout=None, stderr=None,
                  min_available_mib=2048, stop_available_mib=1024):
    before = memory_snapshot()
    if before['available_kib'] < min_available_mib * 1024:
        raise RuntimeError(f'insufficient memory headroom: {before["available_kib"]//1024} MiB available; '
                           f'{min_available_mib} MiB required')
    metrics = {'before': before, 'minimum_available_kib': before['available_kib'], 'stop_reason': None}
    started = time.monotonic()
    proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr)
    stopped = threading.Event()

    def sample():
        while not stopped.is_set():
            try:
                now = memory_snapshot()
            except OSError as error:
                metrics['stop_reason'] = f'memory monitor failed: {error}'
                try:
                    os.kill(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                return
            metrics['minimum_available_kib'] = min(metrics['minimum_available_kib'], now['available_kib'])
            reason = None
            if now['available_kib'] < stop_available_mib * 1024:
                reason = 'available memory below safety floor'
            elif now['swap_in_pages'] != before['swap_in_pages'] or now['swap_out_pages'] != before['swap_out_pages']:
                reason = 'swap activity detected'
            if reason and metrics['stop_reason'] is None:
                metrics['stop_reason'] = reason
                try:
                    os.kill(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
            stopped.wait(.2)

    monitor = threading.Thread(target=sample, daemon=True)
    monitor.start()
    try:
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    finally:
        stopped.set()
        monitor.join()
    after = memory_snapshot()
    metrics.update({'after': after, 'wall_seconds': time.monotonic()-started,
                    'peak_rss_kib': usage.ru_maxrss, 'user_cpu_seconds': usage.ru_utime,
                    'system_cpu_seconds': usage.ru_stime, 'major_page_faults': usage.ru_majflt,
                    'minor_page_faults': usage.ru_minflt,
                    'returncode': proc.returncode})
    metrics['swap_in_pages'] = after['swap_in_pages']-before['swap_in_pages']
    metrics['swap_out_pages'] = after['swap_out_pages']-before['swap_out_pages']
    if metrics['swap_in_pages'] or metrics['swap_out_pages']:
        metrics['stop_reason'] = metrics['stop_reason'] or 'swap activity detected at completion'
    metrics['timings_valid'] = proc.returncode == 0 and metrics['stop_reason'] is None
    return proc.returncode, metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--min-available-mib', type=int, default=2048)
    parser.add_argument('--stop-available-mib', type=int, default=1024)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('a command after -- is required')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    try:
        code, metrics = run_monitored(command, min_available_mib=args.min_available_mib,
                                      stop_available_mib=args.stop_available_mib)
    except (RuntimeError, OSError) as error:
        args.output.write_text(json.dumps({'timings_valid': False, 'stop_reason': str(error)}, indent=2)+'\n')
        raise SystemExit(75)
    args.output.write_text(json.dumps(metrics, indent=2)+'\n')
    raise SystemExit(code if metrics['timings_valid'] else 75)


if __name__ == '__main__':
    main()
