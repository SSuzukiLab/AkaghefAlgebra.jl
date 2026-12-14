from __future__ import annotations

from pathlib import Path
from PIL import Image
import hashlib

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "golden" / "axiom_of_M.reference.png"
OUT = ROOT / "golden" / "panels"
OUT.mkdir(parents=True, exist_ok=True)

# Pixel boxes refer to the bundled 250-dpi render. They are review aids, not
# semantic or layout acceptance data.
CROPS = {
    "01_associativity.png": (50, 20, 505, 300),
    "02_unit.png": (500, 20, 1060, 300),
    "03_coassociativity.png": (50, 285, 505, 545),
    "04_counit.png": (500, 285, 1060, 545),
    "05_bialgebra_compatibility.png": (45, 520, 590, 860),
    "06_antipode.png": (570, 520, 1060, 860),
}

image = Image.open(SOURCE)
for name, box in CROPS.items():
    image.crop(box).save(OUT / name)

for path in sorted(OUT.glob("*.png")):
    print(path.name, hashlib.sha256(path.read_bytes()).hexdigest())
