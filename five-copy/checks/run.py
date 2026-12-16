"""Run all independent finite checks from any working directory."""
from pathlib import Path
from hashlib import sha256
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ('circuit', 'entangled', 'supports', 'sectors', 'peak', 'printed', 'haar',
          'phasepoint', 'physical', 'adaptive', 'shear')


def main():
    for name in CHECKS:
        path = ROOT / (name + '.py')
        digest = sha256(path.read_bytes()).hexdigest()
        print(digest, ' ' + path.name, flush=True)
        subprocess.run([sys.executable, '-I', '-B', '-S', str(path)], check=True)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise RuntimeError('source changed during check')
    print(f'PASS. All {len(CHECKS)} finite checks completed.')


if __name__ == '__main__':
    main()
