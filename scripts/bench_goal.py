#!/usr/bin/env python3
"""Matched RCS/LeanVM runs, one process at a time, with thread scaling checks."""
import argparse
import hashlib
import datetime
import json
import os
from pathlib import Path
import random
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--binary', type=Path, default=ROOT/'target/release/examples/validate')
p.add_argument('--output', type=Path, required=True)
p.add_argument('--baseline-binary', type=Path)
p.add_argument('--counts', type=int, nargs='+', default=[512,4096,16384])
p.add_argument('--threads', type=int, nargs='+', default=[1,2,4,8])
p.add_argument('--repeats', type=int, default=5)
p.add_argument('--first-cpu', type=int, default=2)
a = p.parse_args()
a.output.mkdir(parents=True, exist_ok=True)
assert not (a.output/'results.json').exists(), 'Choose a fresh output directory to preserve previous measurements.'
binaries={'current': a.binary}
if a.baseline_binary: binaries['baseline']=a.baseline_binary
meta = dict(binary=str(a.binary.resolve()), binary_sha256=hashlib.sha256(a.binary.read_bytes()).hexdigest(),
            binaries={k:dict(path=str(v.resolve()),sha256=hashlib.sha256(v.read_bytes()).hexdigest()) for k,v in binaries.items()},
            counts=a.counts, threads=a.threads, repeats=a.repeats,
            started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),command=" ".join(os.sys.argv),
            cpu_info=Path('/proc/cpuinfo').read_text(), load_before=Path('/proc/loadavg').read_text(),
            allowed_cpus=sorted(os.sched_getaffinity(0)), clock='std::time::Instant', allocator='LeanVM allocator::Jemalloc (dirty_decay_ms=-1, THP=always)' )
(a.output/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
tasks=[(n,t,m,v) for n in a.counts for t in a.threads for m in ['rcs-keccak','lean-experimental-keccak'] for v in binaries]
random.Random(57).shuffle(tasks)
rows=[]; hashes={}; started=time.monotonic()
for i,(n,t,m,variant) in enumerate(tasks):
    cpus=list(range(a.first_cpu,a.first_cpu+t))
    assert set(cpus)<=os.sched_getaffinity(0)
    cmd=['taskset','-c',','.join(map(str,cpus)),str(binaries[variant]),m,'--count',str(n),
         '--components','1','--depth','24','--threads',str(t),'--repeats',str(a.repeats)]
    r=subprocess.run(cmd,cwd=ROOT,text=True,capture_output=True,check=True)
    row=json.loads(r.stdout)
    assert row['threads']==t and row['result']['verified']
    h=row['result']['proof_hash']; key=(n,m,row.get('protocol_version'))
    assert hashes.setdefault(key,h)==h, ('thread-dependent proof',n,t,m)
    row['case']=dict(count=n,threads=t,mode=m,cpus=cpus,variant=variant)
    rows.append(row)
    with (a.output/'raw.jsonl').open('a') as f:f.write(json.dumps(row)+'\n')
    (a.output/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    s=row['result']['timings']['summary']
    prep=s['prepare_witness']['wall_median_ms']; core=s['core_reduction']['wall_median_ms']
    print(f'{i+1}/{len(tasks)} n={n} threads={t} {variant} {m}: prepare={prep:.3f} core={core:.3f} total={prep+core:.3f} ms',flush=True)
meta.update(elapsed_seconds=time.monotonic()-started,load_after=Path('/proc/loadavg').read_text())
(a.output/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
