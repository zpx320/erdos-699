from pathlib import Path
import hashlib
import subprocess
import sys

root = Path(__file__).resolve().parent
for line in (root/'SHA256SUMS').read_text().splitlines():
    digest, name = line.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)
for folder, program, *args in [
    ('certificates/index45','verify_records.py'), ('certificates/index45','verify_699_i4.py'), ('certificates/index45','verify_699_i5.py'),
    ('certificates/index45','audit.py'), ('certificates/index45','small_cofactor.py'),
    ('certificates/index45','check_curve_table.py','curves__S_2_p_pMax250.txt'),
    ('erdos699-effective-finiteness', 'verify_constants.py'),
    ('certificates/index3','check_constants.py'), ('certificates/index3','verify.py'),
]:
    subprocess.run([sys.executable, '-B', '-S', program,*args], cwd=root/folder,check=True)
