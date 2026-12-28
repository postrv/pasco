"""Run in this folder after cargo build --locked --offline --release --bin pasco."""
from pathlib import Path
import subprocess
import json
import sys

pasco = sys.argv[1] if len(sys.argv)>1 else '../release/pasco'
data = []
for n in [3, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17]:
    # Increasing rank with a rising threshold. No two tests force one another.
    # Alternatively, increase only the thresholds. All but one test are redundant.
    for workload in ['independent','nested']:
        query = [(80+i if workload=='independent' else 94,100+10*i) for i in range(n)]
        body = ' && '.join(f'OrderStatistic(batch, {rank}) >= {t}ms' for rank,t in query)
        law = f'''service Review {{
  input batch: Batch<Milliseconds:u32,100>
  law flag = {body}
  grant {{ fuel <= 60000 cost oblivious domain out {{ observe flag; quota 1 }} }}
  emit out <- flag
  evolve {{ preserves exact_output improves work verify <= 256000 }}
}}'''
        impl = 'implement flag = '+' && '.join(f'CountAtLeast(batch, {t}ms) >= {100-rank}' for rank,t in query)
        lf=Path('gate.law.pasco');pf=Path('gate.impl.pasco')
        lf.write_text(law);pf.write_text(impl)
        p=subprocess.run([pasco,'diff','--law',lf,'--impl',pf,'--json'],capture_output=True,text=True)
        row=json.loads(p.stdout)
        if row['code'] not in (0,4) or row['code'] != p.returncode: raise ValueError(row)
        print(n,workload,row['status'],row['verify_used'])
        data.append([n,workload,row['status'],row['verify_used']])
Path('scale.json').write_text(json.dumps(data,indent=2))
