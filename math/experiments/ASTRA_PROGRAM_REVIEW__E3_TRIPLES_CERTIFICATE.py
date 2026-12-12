"""Exact alternative E3 certificate. Imports only the adjacent rational helpers."""
from fractions import Fraction as F
from math import prod
import ASTRA_PROGRAM_REVIEW__E3_FOUR_PHASE_CERTIFICATE as e


def main():
    D = 10**16
    rows = ((1481997478863000, 1322897638169260, 0, 3749424134631580),
            (4885795414099820, 0, 2046185125363740, 1975773359233060),
            (1135041167346330, 1635967744856670, 3843427609323670, 0),
            (0, 5688492656477970, 2366376711790370, 328062486287767))
    e.active = [(t,i) for t in e.phases for i in e.players if rows[t][i]]
    e.R[15] = (28, 31, 88, 89)
    rates = [F(rows[t][i], D) for t,i in e.active]
    q = e.hazards(rates)
    radius = F(1, 10**9)
    e.check(all(F(3,100) < p-radius and p+radius < F(6,10) for p in rates))
    e.check(all(prod(1-q[t][j]+radius for t,j in e.active if j!=i)
                < F(1,5) for i in e.players))
    survival = prod(1-p for p in rates)
    values = []
    for t in e.phases:
        for i in e.players:
            v = F(0)
            for u in range(t+3,t-1,-1):
                a,b = e.endpoints(q[u%4], i, v)
                p = q[u%4][i]
                v = p*a+(1-p)*b
            values.append(F(round(D*v/(1-survival)),D))
    e.check(all(abs(v)+radius<18 for v in values))
    z = rates+values
    residual, margins = e.system(z)
    e.check(len(z)==len(residual)==28 and len(margins)==4)
    columns = []
    for j in range(len(z)):
        y = z.copy()
        y[j] += 1
        w,_ = e.system(y)
        columns.append([a-b for a,b in zip(w,residual)])
    inv = e.inverse(list(zip(*columns)))
    bound = max(sum(map(abs,row)) for row in inv)
    error = max(map(abs,residual))
    print("Center values over 10^16", [int(v*D) for v in values])
    print("Inverse ceiling", 1+bound//1)
    print("Error ceiling times 10^16", 1+error*D//1)
    print("Quiet buffers times 100000", [v*10**5//1 for v in margins])
    e.check(5760*radius*bound < F(1,2))
    e.check(bound*error < radius/2)
    e.check(min(margins) > F(1,1000)+541*radius)
    print("PASS")


if __name__ == "__main__":
    main()
