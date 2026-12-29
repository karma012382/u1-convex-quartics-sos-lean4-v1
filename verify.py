"""Replay all four exact calculations using the Python standard library."""
import ast
import sys
import subprocess
import os
from pathlib import Path

def main():
    if sys.argv[1:] not in ([], ['--force-fail']):
        return 2
    base = Path(__file__).resolve().parent
    files = sorted(base.joinpath('checks').glob('*.py'))
    if [p.stem for p in files] != ['axis', 'blocks', 'cycle', 'moment']:
        return 2
    div = fl = bad = 0
    for path in [Path(__file__), *files]:
        for node in ast.walk(ast.parse(path.read_bytes())):
            div += isinstance(node, ast.Div)
            fl += isinstance(node, ast.Constant) and type(node.value).__name__ in ('float','complex')
            fl += isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ('float','complex')
    force = bool(sys.argv[1:])
    for path in files:
        print('Checking', path.stem, flush=True)
        r = subprocess.run([sys.executable,'-I','-B','-X','utf8',str(path),*sys.argv[1:]],
            creationflags=0x4000 if os.name=='nt' else 0, capture_output=True)
        print(r.stdout.decode('utf8'),end='')
        if r.stderr or r.returncode != int(force) or b'EXIT=' + str(int(force)).encode() not in r.stdout:
            print(r.stderr.decode('utf8',errors='replace'))
            bad += 1
    code = 2 if bad or div or fl else int(force)
    print(f'FloatOps={fl} AstDiv={div} BAD={bad+4*int(force)} rejected={4*int(force)-bad if force else 0} EXIT={code}')
    return code

if __name__=='__main__':
    sys.exit(main())

