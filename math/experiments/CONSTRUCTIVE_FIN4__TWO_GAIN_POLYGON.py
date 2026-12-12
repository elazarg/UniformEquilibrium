"""Exact two-gain remainder for the 4:20 word-197577 direction.

Run python3 math/experiments/CONSTRUCTIVE_FIN4__TWO_GAIN_POLYGON.py.
The proof and the list of included tests are in the polygon section of
CONSTRUCTIVE_FIN4__STATIONARY_RETURN_ON_THE_W9_PRICE_LINE.md.
"""

from fractions import Fraction as F


# Each outer row is in donor order 0,1. Each volunteer row is in
# outsider order 2,3. Positive entries here denote loss magnitudes.
losses = ((4, 20), (20, 4))
volunteer_pair_losses = ((100, 10), (10, 100))
mate_gain = 10
cutoffs = []
for j, (loss_0, loss_1) in enumerate(losses):
    u = F(1, volunteer_pair_losses[1][j])
    v = F(1, volunteer_pair_losses[0][j])
    cost_intercept = loss_0 * u + loss_1 * v
    assert cost_intercept == F(3, 5) and u * v == F(1, 1000)
    assert sorted((loss_0 / v, loss_1 / u)) == [200, 400]
    for f in range(2):
        r = F(mate_gain, volunteer_pair_losses[1-f][j])
        # With f sure the owner's gain is r plus this coefficient/h_j.
        coefficient = losses[j][f] * (mate_gain - volunteer_pair_losses[f][j] * r)
        if f == j:
            assert -coefficient / r == 360
        else:
            assert coefficient > 0
            # Quiet observer requires h_e <= slope*h_j + intercept.
            slope = (losses[1-j][f] + r) / losses[j][f]
            cutoffs.append((slope, r))
assert cutoffs == [(F(41, 200), F(1, 10))] * 2
assert F(3, 5) - F(360, 1000) > F(3, 5) / 5  # distinct cap owners

slope, intercept = cutoffs[0]
low, high = 200, 360
lower_at_low = slope * low + intercept
lower_at_high = slope * high + intercept
vertices = [(low, lower_at_low), (high, lower_at_high), (high, high),
            (lower_at_high, high), (lower_at_low, low), (low, low)]
area = sum(x * yy - xx * y for (x, y), (xx, yy)
           in zip(vertices, vertices[1:] + vertices[:1])) / 2
assert area == 71200
print("Closure vertices:", ", ".join(f"({x}, {y})" for x, y in vertices))
print("Open remainder area:", area)
