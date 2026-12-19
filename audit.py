"""Check the Lake receipt against every local theorem and the allowed Lean foundations."""
import re
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
log = Path(sys.argv[1]).read_text()
if not __debug__:
    raise SystemExit('Enable assertions')
assert 'Build completed successfully' in log and not re.search('warning:|error:|sorryAx', log)
declarations = []
for path in [root/'Discipline.lean', *sorted((root/'Discipline').glob('*.lean'))]:
    source = path.read_text()
    forbidden = re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b', source)
    assert not forbidden, (path.name, forbidden)
    stack = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif line.startswith('end '):
            assert stack.pop() == line.split()[1]
        elif line.startswith(('theorem ', 'lemma ')):
            declarations.append('.'.join(stack+[line.split()[1]]))
    assert not stack
checked = re.findall(r"^#print axioms (\S+)$", (root/'Discipline.lean').read_text(), re.M)
assert sorted(checked) == sorted(declarations) and len(set(checked)) == len(checked)
deps = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
assert len(deps) == len(checked) and sorted(t for t,_ in deps) == sorted(checked)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all(set(a.split(', ')) <= allowed for _,a in deps)
print('lake build --offline PASS')
print(f'Local theorems {len(checked)} | axiom audits {len(deps)} | sorry 0 | custom axioms 0')
for t,a in sorted(deps):
    print(f"'{t}' depends on axioms: [{a}]")
