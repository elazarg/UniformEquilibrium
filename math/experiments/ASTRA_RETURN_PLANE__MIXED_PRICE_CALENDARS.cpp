// Numerical search in the three marked rewards, at the fixed W8 additive table.
// This is a floating-point experiment, not a rigorous root certificate.
// The two integer arguments give the denominator and numerator of the mesh.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>

namespace {
constexpr double tolerance = 1e-11;
struct Prices {
    double A, B, C;
    double a() const { return A - 2; }
    double b() const { return B + 2.4; }
    double h() const { return 2.8 + A + 2 * B; }
    double k() const { return C - A - B; }
};

bool stationary(const Prices& p) {
    if (p.C <= -.6 || p.C >= 3) return true;
    for (bool full : {false, true}) {
        for (int j = 1; j <= 40; ++j) {
            double t = j / 40. * (full ? 49./68. : .5);
            double x = t * (full ? 41./49. : 1);
            double y = t * (full ? 68./49. : 2);
            double z = t * (full ? 12./49. : 0);
            double absorb = 1-(1-x)*(1-y)*(1-z);
            double extra = (p.A*x + p.B*y + p.k()*x*y)*(1-z);
            double passive = t * (full ? 37./245. : -1.4);
            double difference = absorb*extra - passive*(1+2*absorb);
            if ((full ? difference : -difference) > tolerance) return true;
        }
    }
    return false;
}

bool diagonal(const Prices& p) {
    if (p.h() < 0) return false;
    for (int j = 1; j < 100; ++j) {
        double r = .005*j;
        double offer = (p.h()+2*p.k()*r)*r;
        if (offer >= 0 && offer+1.4*r > (1-r)*(1-2*r)*(2035./10183.)+tolerance)
            return true;
    }
    return false;
}

bool quiet_on_01(const Prices& p, double X, double Y) {
    if (X <= 0 || Y <= 0 || p.B >= 1.2) return false;
    double x=Y/(2+Y), y=X/(4+X);
    if (y >= 2./3.) return false;
    double slope=p.k()-1.68;
    double margin=(p.A-1)+(p.B-1.2)*y/x+slope*y;
    x=x/(2+x); y=3*y/(4+3*y);
    return margin < -tolerance &&
        (p.A-1)+(p.B-1.2)*y/x+std::max(0.,slope*y) < -tolerance;
}

struct Residual { double first, second; };

// The first two values are the current values of players 0 and 1.
bool word(const Prices& p, int dates, bool initial01, double f, double g,
          bool guards, Residual& residual) {
    double f0=f, g0=g, X=f/2, Y=g/6;
    double z=initial01 ? 1.2*X-Y+.56*X*Y : 0;
    double survival=1, passive2=0;
    if (guards && initial01 && !quiet_on_01(p,X,Y)) return false;
    for (int j=0; j<dates; ++j) {
        double c=(p.a()*g+p.b()*f)/6+p.k()*g*f/36-z;
        double linear=p.h()+p.k()*(g/3+f/6);
        double discriminant=linear*linear-8*p.k()*c;
        if (discriminant<0) return false;
        double divisor=linear+std::copysign(std::sqrt(discriminant),linear);
        if (std::abs(divisor)<1e-13) return false;
        double r=-2*c/divisor, x=r+g/6, y=2*r+f/6;
        if (guards && (std::min({r,x,y})<1e-8 || std::max({r,x,y})>1-1e-8))
            return false;
        passive2+=survival*(x+3*y-5*r);
        survival*=(1-x)*(1-y)*(1-r);
        f=(4./3.)*f/((1-y)*(1-r));
        g=2*g/((1-x)*(1-r));
        z=(z-x+1.2*y)/((1-x)*(1-y));
        if (std::max({std::abs(f),std::abs(g),std::abs(z)})>100) return false;
    }
    double s,pulse;
    if (initial01) {
        s=(2*g-3*f)/7; pulse=(g+4*s)/(6*(1-s));
        double payoff2=(passive2+Y+3*X+2.8*X*Y)/((1+X)*(1+Y));
        residual={z-4*s,payoff2-5*pulse/(1-pulse)};
    } else {
        s=z/4; pulse=passive2/(5+passive2);
        double both_wait=(1-pulse)*(1-s);
        residual={f-both_wait*f0-4*pulse*(1-s)+5*s,
                  g-both_wait*g0-6*pulse*(1-s)+4*s};
    }
    return (!guards || (std::min(s,pulse)>1e-8 && std::max(s,pulse)<1-1e-8))
        && std::isfinite(residual.first) && std::isfinite(residual.second);
}

double norm(Residual value) { return std::abs(value.first)+std::abs(value.second); }

bool solve_word(const Prices& p, int dates, bool initial01, double f, double g) {
    constexpr double step=1e-7;
    Residual old,first,second,next;
    for (int j=0; j<36; ++j) {
        if (!word(p,dates,initial01,f,g,false,old)) return false;
        if (norm(old)<1e-12)
            return std::min(f,g)>1e-6 && word(p,dates,initial01,f,g,true,old);
        if (!word(p,dates,initial01,f+step,g,false,first) ||
            !word(p,dates,initial01,f,g+step,false,second)) return false;
        double a=first.first-old.first, b=second.first-old.first;
        double c=first.second-old.second, d=second.second-old.second;
        double determinant=a*d-b*c;
        if (std::abs(determinant)<1e-32) return false;
        double df=step*(d*old.first-b*old.second)/determinant;
        double dg=step*(a*old.second-c*old.first)/determinant;
        bool decreased=false;
        for (double scale=1; scale>1e-6; scale*=.5) {
            double ff=f-scale*df,gg=g-scale*dg;
            if (std::min(ff,gg)<=0 || std::max(ff,gg)>1) continue;
            if (word(p,dates,initial01,ff,gg,false,next) && norm(next)<norm(old)) {
                f=ff;g=gg;decreased=true;break;
            }
        }
        if (!decreased) return false;
    }
    return false;
}

// At ratio e=r/w this is the smaller root for the current value of player 1.
double next_value(double W,double e) {
    double b=2+W*(2*e+1./6);
    return 2*W/(b+std::sqrt(b*b-4*W*W*e*(e+1./6)));
}
struct Bounds { double Wlo, Whi, dlo, dhi; };

bool invariant_or_step(const Prices& p,Bounds& bounds,bool& invariant) {
    const double d0=(p.a()-1)/12;
    if (d0<0 || bounds.dlo<=d0+tolerance) return false;
    bool have_step=false;
    Bounds image{};
    for (int j=0; j<500; ++j) {
        double E=(2*j+1)/200.;
        double w=next_value(bounds.Whi,E),v=next_value(bounds.Wlo,E);
        double x=(E+1./6)*w, r=E*w, xmin=(E+1./6)*v, rmin=E*v;
        double lo=std::min(p.h(),p.h()+2*p.k()*x);
        double hi=std::max(p.h(),p.h()+2*p.k()*x);
        if (r>=.5 || 1.4+p.h()+std::min(0.,2*p.k()*(r+x))<=tolerance ||
            1.4+hi<=tolerance) continue;
        double low_endpoint=d0+(1.4+std::min(p.h()+2*p.k()*xmin,p.h()+2*p.k()*x))*E/2;
        if (low_endpoint<=0 || (1-rmin)/(1-2*rmin)*low_endpoint<bounds.dhi+tolerance)
            continue;
        double bottom=p.a()/6+std::min(0.,lo)*E;
        double top=p.a()/6+std::max(0.,hi)*E;
        if (bottom>d0+tolerance &&
            d0+(1.4+lo)*E/2>std::max(top,bounds.dhi)+tolerance) {
            invariant=true; return true;
        }
        if (have_step) continue;
        double small=std::max(0.,2*(bounds.dlo*(1-2*r)/(1-r)-d0)/(1.4+hi));
        double nextlo=p.a()/6+std::min(lo*small,lo*E);
        double nexthi=p.a()/6+std::max(hi*small,hi*E);
        if (nextlo>d0+tolerance && nextlo<=nexthi) {
            image={v,next_value(bounds.Whi,small),nextlo,nexthi};
            have_step=true;
        }
    }
    if (have_step) bounds=image;
    return have_step;
}

bool upper_crosses(const Prices& p,double t) {
    double W=14*t,d=8./7,received=0;
    double d0=(p.a()-1)/12;
    for (int n=0; n<12; ++n) {
        auto field=[&](double e) {
            double w=next_value(W,e),r=e*w,x=(e+1./6)*w;
            return (1-r)/(1-2*r)*(d0+(1.4+p.h()+2*p.k()*x)*e/2);
        };
        double lo=0,hi=.005;
        while (hi<6 && field(hi)<d) hi*=1.35;
        double wmax=next_value(W,hi);
        if (field(hi)<d || hi*wmax>=.5 ||
            1.4+p.h()+std::min(0.,2*p.k()*(2*hi+1./6)*wmax)<=0) return false;
        for (int i=0; i<54; ++i) {
            double mid=(lo+hi)/2;
            if (field(mid)<d) lo=mid; else hi=mid;
        }
        double e=(lo+hi)/2,w=next_value(W,e),r=e*w,x=(e+1./6)*w;
        received=2*r+w/6+(1-x)*(1-2*r)*(1-r)*received;
        W=w; d=p.a()/6+(p.h()+2*p.k()*x)*e;
    }
    return received+10./7*W*d+17./42*W<25*t/(1-9*t)-tolerance;
}

bool variable_race(const Prices& p) {
    if (p.a()<=1 || (p.a()-1)/12>=8./7) return false;
    for (double upper : {1./72.,1./144.}) {
        if (upper<.01 && !upper_crosses(p,upper)) continue;
        bool passed=true;
        for (int j=0; j<12 && passed; ++j) {
            Bounds s{14*upper*j/12,14*upper*(j+1)/12,8./7,8./7};
            bool invariant=false;
            for (int n=0; n<3 && !invariant; ++n) {
                if (!invariant_or_step(p,s,invariant)) break;
            }
            passed=invariant;
        }
        if (passed) return true;
    }
    return false;
}

int classify(const Prices& p) {
    if (stationary(p)) return 0;
    if (quiet_on_01(p,.018270326692323768,.010776916803108126)) return 1;
    if (diagonal(p)) return 2;
    for (bool initial01 : {false,true}) {
        for (int n=1; n<=4; ++n) {
            for (double w : {.005,.015,.045,.10,.20}) {
                for (double ratio : {.65,1.,1.5,2.}) {
                    if (solve_word(p,n,initial01,w*std::pow(.75,n),w*ratio*std::pow(.5,n)))
                        return (initial01 ? 6 : 2)+n;
                }
            }
        }
    }
    if (variable_race(p)) return 11;
    return 12;
}
}

int main(int argc,char** argv) {
    const int units=argc>1 ? std::atoi(argv[1]) : 20;
    const int step=argc>2 ? std::atoi(argv[2]) : 1;
    if (units<=0 || units%5 || step<=0) return 2;
    std::array<long,13> counts{};
    for (int A=0;A<=16*units;A+=step) {
        for (int B=-8*units;B<0;B+=step) {
            for (int C=-3*units/5;C<=3*units;C+=step) {
                Prices p{double(A)/units,double(B)/units,double(C)/units};
                int result=classify(p); ++counts[result];
                if (result==12 && counts[result]<=40)
                    std::printf("unmatched %.8f %.8f %.8f\n",p.A,p.B,p.C);
            }
        }
    }
    const std::array<const char*,13> names{
        "stationary", "limiting 01", "diagonal 013", "finite 013 x1", "finite 013 x2",
        "finite 013 x3", "finite 013 x4", "01 then 013 x1", "01 then 013 x2",
        "01 then 013 x3", "01 then 013 x4", "variable 013", "unmatched"};
    for (int j=0;j<13;++j) std::printf("%18s %ld\n",names[j],counts[j]);
    return 0;
}
