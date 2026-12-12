"""Fail on omitted endpoints, extra axioms or failed elaboration."""
import re
import sys
from pathlib import Path

src, result = (Path(f) for f in sys.argv[1:])
prefix = "Amplify.U."
expected = [s if s.startswith("Amplify.") else prefix+s for s in
            re.findall(r"^#print axioms (\S+)\s*$",src.read_text(),re.M)]
actual = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",result.read_text(),re.M)
if not expected or [n for n,_ in actual]!=expected:
    raise SystemExit(f"Missing or unexpected declarations in {result}.\n{expected}\n{actual}")
for n,lst in actual:
    extra = {s.strip() for s in lst.split(",")} - {"propext","Classical.choice","Quot.sound"}
    if extra:
        raise SystemExit(f"{n} uses {sorted(extra)}")
print(f"{src.stem}: {len(expected)} declarations with only standard Lean axioms.")
