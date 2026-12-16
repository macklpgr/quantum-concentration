"""Rebuild every local Lean module from source and validate axiom reports.

No package downloads or writes into the Lean installation or mathlib checkout.
Requires a compiled, pinned mathlib git checkout. See ../README.md.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MATHLIB = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
LEAN = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SOURCES = {f.stem: f for f in ROOT.glob('Five*.lean')}


def order(main):
    visited = set()
    result = []

    def visit(module):
        if module in visited:
            if module not in result:
                raise RuntimeError('cyclic import ' + module)
            return
        visited.add(module)
        for name in re.findall(r'^import (\S+)', SOURCES[module].read_text(), re.M):
            if name.startswith('Five'):
                visit(name)
            elif not name.startswith('Mathlib.'):
                raise RuntimeError('unexpected import ' + name)
        result.append(module)

    visit(main)
    if set(result) != set(SOURCES):
        raise RuntimeError('unlinked module in the source set')
    return result


def report(message):
    print(message, flush=True)


def replay(work, lib, lean):
    env = dict(os.environ, LEAN_NUM_THREADS='1', GIT_OPTIONAL_LOCKS='0')
    env.pop('LEAN_SRC_PATH', None)

    def run(*cmd):
        # Git's machine-readable data is on stdout. On macOS the developer
        # tools can emit setup diagnostics on stderr during a cold start.
        # Leave those visible without parsing them as revisions or paths.
        stderr = None if cmd[0] == 'git' else subprocess.STDOUT
        out = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=stderr,
                             cwd=work, text=True, env=env)
        if out.returncode:
            report(out.stdout)
            raise RuntimeError(f'failed to run {cmd[0]}')
        return out.stdout.strip()

    def check_revision(path, expected):
        revision = run('git', '-C', path, 'rev-parse', 'HEAD')
        if revision != expected:
            raise RuntimeError(f'expected {expected}, found {revision} in {path}')
        if run('git', '-C', path, 'status', '--porcelain', '-uno'):
            raise RuntimeError(f'modified tracked files in {path}')
        return revision

    version = run(lean, '--version')
    if LEAN not in version:
        raise RuntimeError('incorrect Lean pin')
    report(version)
    report('mathlib ' + check_revision(lib, MATHLIB))
    manifest = json.loads((lib / 'lake-manifest.json').read_text())
    packages = lib / manifest['packagesDir']
    cache = Path('.lake/build/lib/lean')
    paths = []
    for dep in manifest['packages']:
        directory = packages / dep['name']
        report(dep['name'] + ' ' + check_revision(directory, dep['rev']))
        paths.append(directory / cache)
    paths.append(lib / cache)
    build = work / 'build'
    build.mkdir()
    overlay = work / 'imports'
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, overlay, *paths]))

    # A partial mathlib cache may omit the small field instance module.
    # Lean resolves the top-level Mathlib namespace in just one root.
    # Link its untouched siblings in a temporary tree, never writing through
    # any link. Fully populated caches need no overlay.
    rel = Path('Mathlib/Algebra/Field/ZMod')
    if not (lib / cache / rel.with_suffix('.olean')).is_file():
        report('Rebuilding Mathlib.Algebra.Field.ZMod from the pinned source')
        prefix = Path('Mathlib')
        for child in ['Algebra', 'Field', 'ZMod']:
            target = overlay / prefix
            target.mkdir(parents=True)
            for item in (lib / cache / prefix).iterdir():
                if item.name != child and not item.name.startswith(child + '.'):
                    (target / item.name).symlink_to(item, target_is_directory=item.is_dir())
            prefix /= child
        run(lean, '-j1', '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
            '-R', lib, '-o', overlay / rel.with_suffix('.olean'), lib / rel.with_suffix('.lean'))

    mods = order('FiveMain')
    required = set()
    for mod in mods:
        src = SOURCES[mod].read_bytes()
        if re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b', src):
            raise RuntimeError('check the source of ' + mod)
        (work / (mod + '.lean')).write_bytes(src)
        # Preserve dotted declaration names such as full.size.
        required.update('Five.' + name for name in
                        re.findall(r'^#print axioms (\S+)$', src.decode(), re.M))
        report(hashlib.sha256(src).hexdigest() + '  ' + mod + '.lean')

    reports = {}
    for mod in mods:
        report('Checking ' + mod)
        out = run(lean, '-j1', '-DwarningAsError=true', '-o',
                  build / (mod + '.olean'), mod + '.lean')
        if out:
            report(out)
        for line in out.splitlines():
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
            if not m:
                raise RuntimeError('unexpected build output ' + line)
            deps = set(m[2].split(', ')) if m[2] else set()
            if deps - ALLOWED:
                raise RuntimeError('unexpected dependency ' + line)
            if m[1] in reports:
                raise RuntimeError('duplicate axiom report for ' + m[1])
            reports[m[1]] = deps
    required.update({'Five.five_copy', 'Five.nonzero_example', 'Five.success_bits',
                     'Five.output_probability', 'Five.power_bound',
                     'Five.fidelity_power', 'Five.fidelity_slope', 'Five.fidelity_lower',
                     'Five.born_sharp', 'Five.shear_trace', 'Five.frame_trace',
                     'Five.cubic_energy', 'Five.fixed_share', 'Five.third_tilt'})
    if required - reports.keys():
        raise RuntimeError(f'missing axiom reports {required - reports.keys()}')
    if reports.keys() - required:
        raise RuntimeError(f'unrequested axiom reports {reports.keys() - required}')
    for mod in mods:
        if SOURCES[mod].read_bytes() != (work / (mod + '.lean')).read_bytes():
            raise RuntimeError('source changed during replay')
    report(f'PASS. {len(mods)} local modules, {len(reports)} axiom reports.')


if __name__ == '__main__':
    library = Path(os.environ['MATHLIB_ROOT']).resolve()
    binary = Path(os.environ['LEAN4_ROOT']).resolve() / 'bin' / 'lean'
    with tempfile.TemporaryDirectory(prefix='five-') as tmp:
        replay(Path(tmp), library, binary)
