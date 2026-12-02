#!/usr/bin/env python3
"""Matched, verified RCS stage comparisons using prebuilt native binaries."""
import argparse, hashlib, json, os, random, statistics, sys
from pathlib import Path
from bench_monitor import run_monitored
ROOT=Path(__file__).resolve().parents[1]
STAGES=('witness','commitment','checks','rcs','ringswitch','jagged','opening','verifier','total')
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def stages(sample):
    h=sample['phases'];prep=h.get('Boolean witness',0.)
    row={'witness':sample['solve_ms']+prep,'commitment':h['Commitment'],'checks':h.get('Boolean GKR',h.get('Flock checks',0.)), 'ringswitch':h['Witness ring switch'],'jagged':h['Jagged'],'opening':h['PCS opening'],'verifier':sample['verify_ms'],'total':sample['solve_ms']+sample['prove_ms']+sample['verify_ms']}
    row['rcs']=sample['prove_ms']-prep-sum(row[k] for k in ('commitment','checks','ringswitch','jagged','opening'))
    assert abs(sum(row[k] for k in STAGES[:-1])-row['total'])<1e-6
    return row

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline',type=Path,required=True);p.add_argument('--candidate',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);p.add_argument('--counts',type=int,nargs='+',default=[1,16])
    p.add_argument('--fixtures',type=int,default=16);p.add_argument('--repeats',type=int,default=3)
    p.add_argument('--fixture-offset',type=int,default=2200);p.add_argument('--cpu',type=int,default=2)
    p.add_argument('--threads',type=int,default=1);p.add_argument('--cpu-list')
    a=p.parse_args();assert a.fixtures>=10 and a.repeats>=3 and a.threads>0 and all(n>0 for n in a.counts)
    affinity=a.cpu_list or (str(a.cpu) if a.threads==1 else f'{a.cpu}-{a.cpu+a.threads-1}')
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    bins={'master':a.baseline.resolve(),'candidate':a.candidate.resolve()}
    meta={'argv':sys.argv,'binaries':{k:{'path':str(v),'sha256':sha(v)} for k,v in bins.items()},'counts':a.counts,'fixtures':a.fixtures,'repeats':a.repeats,'threads':a.threads,'cpu':a.cpu,'cpu_affinity':affinity,'fixture_offset':a.fixture_offset,'statistics':'mean and sample SD across per-fixture means; paired mean differences','scope':'witness + commitment + checks + RCS residual + ringswitch + jagged + opening + verifier; fixture loading, compilation and final serialization excluded','rcs_definition':'complete prover call minus Boolean preparation, commitment, local checks, ringswitch, jagged and PCS opening; includes OOD and flattening','proof_policy':'all repetitions byte-identical to the verified warmup; --profile verifies each repetition; matched fixture hashes across backends; different circuit descriptions and proof formats allowed'}
    (out/'configuration.json').write_text(json.dumps(meta,indent=2)+'\n')
    tasks=[(ci,n,fi,a.fixture_offset+1000*ci+(n+1)*fi) for ci,n in enumerate(a.counts) for fi in range(a.fixtures)]
    random.Random(57).shuffle(tasks);rows=[]
    for ti,(ci,n,fi,offset) in enumerate(tasks):
        data={};order=list(bins) if fi%2==0 else list(reversed(bins))
        for variant in order:
            stem=out/f'n{n}-f{offset}-{variant}'
            cmd=['taskset','-c',affinity,str(bins[variant]),'--count',str(n),'--threads',str(a.threads),'--fixture-offset',str(offset),'--repeats',str(a.repeats),'--profile']
            env=os.environ.copy();env['RAYON_NUM_THREADS']=str(a.threads);env.pop('ZOLTRAAK_DETAILED_PROFILE',None)
            with stem.with_suffix('.stdout').open('w') as stdout,stem.with_suffix('.stderr').open('w') as stderr:
                code,memory=run_monitored(cmd,cwd=ROOT,env=env,stdout=stdout,stderr=stderr)
            stem.with_suffix('.memory.json').write_text(json.dumps(memory,indent=2)+'\n')
            assert code==0 and memory['timings_valid'],(variant,n,offset,memory)
            d=json.loads(stem.with_suffix('.stdout').read_text());data[variant]=d
            assert d['layout']['verified'] and len(d['samples'])==a.repeats
            assert d['count']==n and d['threads']==a.threads
            samples=[stages(s) for s in d['samples']]
            row={'variant':variant,'count':n,'fixture':offset,**{k:statistics.mean(s[k] for s in samples) for k in STAGES},'words':d['layout']['words'],'stack_log':d['layout']['stack_log'],'peak_rss_kib':memory['peak_rss_kib']}
            rows.append(row);(out/'per-fixture.json').write_text(json.dumps(rows,indent=2)+'\n')
            print(f'{ti+1}/{len(tasks)} n={n} f={offset} {variant}: total {row["total"]:.2f} ms; RCS {row["rcs"]:.2f} ms; verified',flush=True)
        assert data['master']['fixture_hash']==data['candidate']['fixture_hash']
        assert data['master']['allocator']==data['candidate']['allocator']
        assert data['master']['security_bits']==data['candidate']['security_bits'] and data['master']['log_inv_rate']==data['candidate']['log_inv_rate']
    summary=[];paired=[]
    for n in a.counts:
        for variant in bins:
            subset=[r for r in rows if r['count']==n and r['variant']==variant]
            summary.append({'variant':variant,'count':n,**{k:{'mean_ms':statistics.mean(r[k] for r in subset),'sd_ms':statistics.stdev(r[k] for r in subset)} for k in STAGES},'max_rss_mib':max(r['peak_rss_kib'] for r in subset)/1024})
        for k in STAGES:
            diffs=[]
            for _,nn,_,offset in tasks:
                if nn!=n:continue
                vals={r['variant']:r[k] for r in rows if r['count']==n and r['fixture']==offset}
                diffs.append(vals['candidate']-vals['master'])
            paired.append({'count':n,'stage':k,'candidate_minus_master_mean_ms':statistics.mean(diffs),'sd_ms':statistics.stdev(diffs)})
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');(out/'paired.json').write_text(json.dumps(paired,indent=2)+'\n')
    lines=[f'Mean +/- sample SD, ms; {a.fixtures} fixtures x {a.repeats} repetitions; {a.threads} thread(s).']
    for n in a.counts:
        lines+=['',f'{n} signature(s)',f'{"Stage":17} {"Master":>19} {"Candidate":>19}','-'*58]
        for k in STAGES:
            vals=[next(r[k] for r in summary if r['count']==n and r['variant']==v) for v in bins]
            lines.append(f'{k:17} '+ ' '.join(f'{v["mean_ms"]:8.2f} +/- {v["sd_ms"]:5.2f}' for v in vals))
    report='\n'.join(lines)+'\n';(out/'report.txt').write_text(report);print(report,flush=True)
if __name__=='__main__':main()
