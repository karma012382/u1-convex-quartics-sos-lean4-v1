"""Compile the source files inside a configured Mathlib environment."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ORDER = ('Arithmetic', 'AxisNumbers', 'Shield', 'RealForms', 'CircleForms',
         'BalancedShift', 'SplitForms', 'Schmidt', 'Axis')
STANDARD = ['propext', 'Classical.choice', 'Quot.sound']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--nanoda', action='store_true')
    ap.add_argument('--module', choices=ORDER, action='append',
                    help='Build selected modules with dependencies.')
    args = ap.parse_args()
    src = Path(__file__).resolve().parent.joinpath('lean')
    selected = set(args.module or ORDER)
    for mod in reversed(ORDER):
        if mod in selected:
            selected.update(re.findall(r'^import (\w+)$',
                src.joinpath(mod + '.lean').read_text(encoding='utf8'), re.M))
    with tempfile.TemporaryDirectory() as td:
        paths = [td] + [str(Path(p).resolve()) for p in
                        os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(paths))

        def run(*cmd, **options):
            return subprocess.run(cmd, env=env, cwd=td, check=True,
                creationflags=0x4000 if os.name == 'nt' else 0, **options)

        version = run('lean', '--version', stdout=subprocess.PIPE).stdout
        if b'4.35.0' not in version:
            raise SystemExit('Lean 4.35.0 required')
        for mod in ORDER:
            if mod not in selected:
                continue
            print('Building', mod, flush=True)
            file = mod + '.lean'
            shutil.copyfile(src.joinpath(file), Path(td).joinpath(file))
            run('lean', '-j1', '-DwarningAsError=true', '-o', mod + '.olean', file)
            run('leanchecker', mod)
            if args.nanoda:
                names = re.findall(r'^#print axioms (\S+)',
                    src.joinpath(file).read_text(encoding='utf8'), re.M)
                if not names:
                    raise SystemExit('Missing export declarations')
                ex = Path(td).joinpath('module.export')
                with ex.open('wb') as stream:
                    run('leanexport', mod, '--', *names, stdout=stream)
                permitted = [] if mod in ('Arithmetic', 'AxisNumbers') else STANDARD
                cfg = dict(export_file_path=str(ex), num_threads=1,
                    permitted_axioms=permitted, unpermitted_axiom_hard_error=True,
                    nat_extension=True, string_extension=True, print_success_message=True)
                Path(td).joinpath('config.json').write_text(json.dumps(cfg), encoding='utf8')
                run('nanoda_bin', 'config.json')


if __name__ == '__main__':
    main()

