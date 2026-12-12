"""Run python3 math/experiments/FIN4_W9_TWO_TRIPLES_ON_THE_ISOLATED_CHILD.py."""
from fractions import Fraction as F

from CODEX_COORDINATOR__TWO_ROW_HIGH_PERIODIC import (
    D, Iv, Jet, float_inverse, mag, mid,
)

CENTER = tuple(map(F, (
    '2.51555049654356', '1.34729441374972', '3.37414618543977',
    '.19006710282461', '1.25772114727917', '1.49438709907808',
)))
N = len(CENTER)


def residual(data, p, q, t):
    # Phase I odds are h,b,c and phase II odds are a,v,w.
    H, Y, a, b, V, W = data
    h, y, v, w = H/1000, 1000*Y, V/1000, W/1000
    c = y*t
    qh = b*c/((1+b)*(1+c))
    qa = (999*w+v*w)/((1+v)*(1+w))
    qb1 = (4*c+(1+t)*h*y)/((1+h)*(1+c))
    qb2 = (4*w+a*w)/((1+a)*(1+w))
    qc1 = (999*h+4*b+h*b*(1000+p))/((1+h)*(1+b))
    qc2 = (-F(9,10)*a+4*v+a*v*(F(1,10)+q))/((1+a)*(1+v))
    vh = (3*a-v-w-1000*a*(v+w)+qh)/((1+a)*(1+v)*(1+w))
    va = (3*h-b-c+1000*h*b+qa)/((1+h)*(1+b)*(1+c))
    contacts = (
        vh-(b+c+b*c), va-(v+1000*w+v*w), 1000*(h+c+h*c-qb2),
        a+w+a*w-qb1, qc1-(a/10+v+a*v/10), qc2-(1000*h+b+1000*h*b),
    )
    guards = (qh-(-3*a+v+w+a*(v+w)+v*w+a*v*w),
              qa-(-10*h+b+1000*c+h*b+40*h*c+b*c+10*h*b*c))
    phase_one = (qh, va, qb1, qc1)
    return contacts, guards, phase_one


def derivatives(radius, p, q, t):
    data = [Jet(Iv.box(z, radius), [Iv(int(i == j)) for j in range(N)])
            for i, z in enumerate(CENTER)]
    return residual(data, p, q, t)[0]


def main():
    radius = F(1, 1000)
    half_price_width = F(1, 4)
    tmax = F(1, 10**11)
    p = Iv.box(-7000, half_price_width)
    q = Iv.box(4000, half_price_width)
    t = Iv.box(tmax/2, tmax/2)
    point = [Iv(z) for z in CENTER]
    fcenter = residual(point, p, q, t)[0]
    native = derivatives(0, Iv(-7000), Iv(4000), Iv(0))
    inverse = float_inverse([[float(mid(z)) for z in fi.d] for fi in native])
    pre = [[F.from_float(z) for z in row] for row in inverse]
    box_jac = derivatives(radius, p, q, t)
    norm = 0
    image_radius = 0
    for i, row in enumerate(pre):
        shift = mag(sum(c*z for c, z in zip(row, fcenter)))
        lipschitz = sum(mag(Iv(int(i == j))-sum(c*f.d[j] for c, f in zip(row, box_jac)))
                        for j in range(N))
        norm = max(norm, lipschitz)
        image_radius = max(image_radius, shift + lipschitz*radius)
    box = [Iv.box(z,radius) for z in CENTER]
    assert all(z.lo > 0 for z in box)
    _, guards, phase_one = residual(box, p, q, t)
    assert all(g.lo > D for g in guards)
    print('Lipschitz bound', float(norm), 'image/self radius', float(image_radius/radius))
    assert image_radius < radius and norm < 1
    print('Quiet margins', [g.lower() for g in guards])
    print('Phase I centered target enclosures', phase_one)


if __name__ == '__main__':
    main()
