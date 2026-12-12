"""Certify private returns near the bounded W9 split line L=-3/5.

Run OPENBLAS_NUM_THREADS=1 python3 math/experiments/FIN4_W9_SPLIT_LINE_AT_NEGATIVE_THREE_FIFTHS.py.
The exact multiple-shooting checker is shared with the previous split line.
"""
from fractions import Fraction as Q
import sys
from functools import partial
import numpy as np
from CODEX_CLASS_ATTACK__MATCHED_SPLIT_CONTINUATION import certify_box, propose_table, system, six_comparisons

LOW = -Q(3,5)
WIDTH = Q(1,10000)
SEED = (1.3, .07, .65)


def short_word(table,widths):
    rosters = (
        (((0,2),(1,),(0,2),(1,3)), (.610,.400,.691,.205,.569,.302,.667)),
        (((0,),(1,3),(0,2),(3,)), (.3559,.2072,.5901,.6856,.7225,.8681)),
        (((2,),(1,3),(0,2),(1,)), (.645,.50,.681,.705,.567,.797)),
        (((2,),(1,3),(0,2),(1,)), (.645,.518,.682,.740,.718,.946)),
        (((2,),(1,3),(0,2),(3,),(0,2),(1,)), (.613,.633,.595,.684,.729,.898,.653,.009,.628)),
    )
    for four,seed in rosters:
        compare = partial(six_comparisons,groups=four)
        for rotation in (0,2,1,3):
            order = lambda v: v[rotation:]+v[:rotation]
            T = order(list(map(float,table)))
            x = np.array(seed)
            for _ in range(15):
                f = np.array(compare(x,T,False)[0])
                if max(abs(f))<1e-11:
                    if min(compare(x,T,False)[1])>0 and certify_box(x,order(table),order(widths),compare):
                        return len(four)
                    break
                J = np.column_stack([(compare(x+u,T,False)[0]-f)/1e-7 for u in 1e-7*np.eye(len(x))])
                try:
                    x -= np.linalg.solve(J,f)
                except np.linalg.LinAlgError:
                    break
    return False


def certificate(a, b, p, q):
    table = [LOW,LOW,(a+b)/2,(p+q)/2]
    widths = [WIDTH,WIDTH,WIDTH+(b-a)/2,WIDTH+(q-p)/2]
    for count in ((4,6,8,10,12) if max(p,a)>0 else (8,6,10,12)):
        for rotation in (0,2,1,3):
            native = list(map(float,table))
            z = propose_table(native,count,SEED,rotation)
            if z is None:
                continue
            order = lambda v: v[rotation:]+v[:rotation]
            if min(system(z,order(native),False)[1])<=0:
                continue
            if certify_box(z,order(table),order(widths)):
                return count
    if max(a,p)>0:
        return -short_word(table,widths)
    return 0


def sweep(lower,upper,square=False,other=None):
    p,q = (lower,upper) if other is None else other
    stack = [(lower,upper,p,q,0)]
    totals = {}
    while stack:
        a,b,p,q,depth = stack.pop()
        count = certificate(a,b,p,q)
        if count:
            totals[count] = totals.get(count,0)+1
        elif depth>=24:
            raise ArithmeticError(f"Unverified box {(a,b,p,q)}")
        elif not square:
            m=(a+b)/2
            stack.extend(((a,m,a,m,depth+1),(m,b,m,b,depth+1)))
        elif b-a>=q-p:
            m=(a+b)/2
            stack.extend(((a,m,p,q,depth+1),(m,b,p,q,depth+1)))
        else:
            m=(p+q)/2
            stack.extend(((a,b,p,m,depth+1),(a,b,m,q,depth+1)))
    return totals


if __name__ == "__main__":
    if sys.argv[1:]==["--square"]:
        print(sweep(LOW,-Q(8,25),True))
    elif sys.argv[1:]==["--mixed"]:
        print(sweep(LOW,-Q(8,25),True,(Q(7,20),Q(2,3))), flush=True)
        print(sweep(Q(7,20),Q(2,3),True,(LOW,-Q(8,25))))
    elif not sys.argv[1:]:
        print(sweep(LOW,-Q(1,10)))
    else:
        raise ValueError("Optional argument is --square or --mixed.")
