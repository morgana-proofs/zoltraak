import sys
import tempfile
import unittest
from unittest.mock import patch

from bench_monitor import run_monitored


def snapshot(swap=0, available=8*1024*1024):
    return {'available_kib': available, 'swap_used_kib': swap*4,
            'swap_in_pages': swap, 'swap_out_pages': 0}


class MonitorTests(unittest.TestCase):
    def test_success_accounts_cpu_rss_and_exit_status(self):
        with tempfile.TemporaryFile(mode='w+') as stdout, patch('bench_monitor.memory_snapshot', return_value=snapshot()):
            code, metrics = run_monitored([sys.executable, '-c', 'print(123)'], stdout=stdout)
            stdout.seek(0)
            self.assertEqual(stdout.read().strip(), '123')
        self.assertEqual(code, 0)
        self.assertTrue(metrics['timings_valid'])
        self.assertGreater(metrics['peak_rss_kib'], 0)

    def test_low_headroom_prevents_launch(self):
        with patch('bench_monitor.memory_snapshot', return_value=snapshot(available=1024)), patch('bench_monitor.subprocess.Popen') as popen:
            with self.assertRaisesRegex(RuntimeError, 'insufficient memory'):
                run_monitored(['must-not-run'])
            popen.assert_not_called()

    def test_swap_activity_terminates_and_invalidates_run(self):
        calls = 0
        def pressure():
            nonlocal calls
            calls += 1
            return snapshot(swap=int(calls > 1))
        with patch('bench_monitor.memory_snapshot', side_effect=pressure):
            code, metrics = run_monitored([sys.executable, '-c', 'import time; time.sleep(10)'])
        self.assertFalse(metrics['timings_valid'])
        self.assertEqual(metrics['stop_reason'], 'swap activity detected')
        self.assertGreater(metrics['swap_in_pages'], 0)


if __name__ == '__main__':
    unittest.main()
