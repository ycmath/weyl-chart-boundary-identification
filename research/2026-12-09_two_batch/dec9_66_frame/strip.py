"""Check the only Parseval-admissible multiplicities in a 12-cell strip."""
from itertools import combinations
from collections import Counter
import json

planes = [sum(1<<x for x in range(16) if (x&v).bit_count()%2 == b)
          for v in range(1,16) for b in range(2)]
hist = Counter()
for missing in combinations(range(16),4):
    used = 65535 ^ sum(1<<x for x in missing)
    least = min((used&B).bit_count() for B in planes)
    assert least <= 4
    hist[least] += 1
print(json.dumps(dict(hist)))
