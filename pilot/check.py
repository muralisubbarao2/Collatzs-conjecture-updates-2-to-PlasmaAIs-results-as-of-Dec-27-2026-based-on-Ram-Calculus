"""Build the standalone review candidate. No network or prior objects required."""
from pathlib import Path
import os, sys, subprocess, tempfile, hashlib
p=Path(__file__).resolve().parent
lean=sys.argv[1] if len(sys.argv)>1 else 'lean'
with tempfile.TemporaryDirectory(prefix='signed-box-') as tmp:
    env=dict(os.environ,LEAN_PATH=tmp)
    def run(args):
        r=subprocess.run([lean]+args,cwd=p,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        print(r.stdout,flush=True)
        if r.returncode: raise SystemExit(r.returncode)
        return r.stdout
    if 'version 4.34.1,' not in run(['--version']): raise SystemExit('Use Lean 4.34.1')
    for scope in ['RamTwoBlock','RamSignedBox']:
        for mod in ['Statement','Fidelity','Proof']:
            f=Path('Collatz',scope,mod+'.lean')
            out=Path(tmp)/f.with_suffix('.olean')
            out.parent.mkdir(exist_ok=True,parents=True)
            print(mod,hashlib.sha256((p/f).read_bytes()).hexdigest(),flush=True)
            run(['-DautoImplicit=false','-DwarningAsError=true','-o',str(out),str(f)])
    result=run(['Review.lean'])
    if any(k in result for k in ('sorryAx','trustCompiler','ReduceBool')): raise SystemExit('Inspect axiom set')
    print('PASS: statement, scope pins, and classification; standalone, not the upstream gate.')
