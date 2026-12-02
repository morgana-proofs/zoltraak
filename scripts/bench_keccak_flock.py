#!/usr/bin/env python3
"""Compare restored native Keccak encoders on balanced, matched fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import shutil
import statistics
from bench_monitor import run_monitored

ROOT = Path(__file__).resolve().parents[1]


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=ROOT/'target/release/examples/keccak_flock')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--counts', nargs='+', type=int, default=[186, 2976])
    parser.add_argument('--threads', nargs='+', type=int, default=[1, 8])
    parser.add_argument('--fixtures', type=int, default=16)
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--fixture-offset', type=int, default=1600)
    args = parser.parse_args()
    assert args.fixtures >= 10 and args.fixtures % 2 == 0 and args.repeats > 0
    assert 1 in args.threads and all(n > 0 for n in args.counts+args.threads)
    args.output.mkdir(parents=True, exist_ok=True)
    assert not any(args.output.iterdir()), 'Choose an empty output directory'
    binary = args.output/'keccak-flock-bench'
    shutil.copy2(args.binary, binary)
    metadata = {'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
                'source': 'Flock c2d0c248, adapted to d5050a6',
                'scope': 'Keccak-f permutation table; not full XMSS verification',
                'setup_excluded': True, 'counts': args.counts, 'threads': args.threads,
                'fixtures': args.fixtures, 'fixture_offset': args.fixture_offset,
                'repeats': args.repeats, 'backend_order_balanced': True}
    write_json(args.output/'metadata.json', metadata)
    jobs = [(ni, ti, fi, count, threads, args.fixture_offset+fi)
            for ni, count in enumerate(args.counts)
            for ti, threads in enumerate(args.threads) for fi in range(args.fixtures)]
    random.Random(57).shuffle(jobs)
    results, inputs, proofs = [], {}, {}
    for ni, ti, fi, count, threads, fixture in jobs:
        order = ['single', 'triple'] if (ni+ti+fi) % 2 == 0 else ['triple', 'single']
        for packing in order:
            name = f'n{count}-t{threads}-f{fixture}-{packing}'
            command = [str(binary.resolve()), '--count', str(count), '--threads', str(threads),
                       '--packing', packing, '--fixtures', '1', '--repeats', str(args.repeats),
                       '--fixture-offset', str(fixture)]
            print('start', name, flush=True)
            with (args.output/f'{name}.stdout').open('w') as out, (args.output/f'{name}.stderr').open('w') as err:
                code, memory = run_monitored(command, cwd=ROOT, stdout=out, stderr=err)
            write_json(args.output/f'{name}.memory.json', memory)
            if not memory['timings_valid']:
                raise RuntimeError(f'{name}: invalid measurements: {memory["stop_reason"] or code}')
            row = json.loads((args.output/f'{name}.stdout').read_text())
            assert row['count'] == count and row['threads'] == threads and row['packing'] == packing
            assert len(row['results']) == 1
            data = row['results'][0]
            assert data['verified'] and data['fixture'] == fixture and len(data['samples']) == args.repeats
            key = (count, fixture)
            assert inputs.setdefault(key, data['fixture_hash']) == data['fixture_hash']
            identity = (data['proof_hash'], data['proof_bytes'])
            assert proofs.setdefault((packing, *key), identity) == identity, 'thread-dependent proof'
            row['benchmark'] = {'command': command, 'memory': memory}
            results.append(row)
            write_json(args.output/f'{name}.json', row)
            write_json(args.output/'results.json', results)
            print('verified', name, flush=True)
    summary = []
    for count in args.counts:
        for threads in args.threads:
            for packing in ['single', 'triple']:
                rows = [r for r in results if (r['count'], r['threads'], r['packing']) == (count, threads, packing)]
                assert len(rows) == args.fixtures
                medians = [statistics.median(s['prove_ms'] for s in r['results'][0]['samples']) for r in rows]
                verifies = [statistics.median(s['verify_ms'] for s in r['results'][0]['samples']) for r in rows]
                summary.append({'count': count, 'threads': threads, 'packing': packing,
                                'prove_mean_fixture_median_ms': statistics.mean(medians),
                                'prove_fixture_stdev_ms': statistics.stdev(medians),
                                'verify_mean_fixture_median_ms': statistics.mean(verifies),
                                'peak_rss_kib': max(r['benchmark']['memory']['peak_rss_kib'] for r in rows)})
    write_json(args.output/'summary.json', summary)
    metadata.update({'cross_thread_proof_hashes_match': True, 'cross_encoder_fixture_hashes_match': True,
                     'all_proofs_verified': True})
    write_json(args.output/'metadata.json', metadata)
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == '__main__':
    main()
