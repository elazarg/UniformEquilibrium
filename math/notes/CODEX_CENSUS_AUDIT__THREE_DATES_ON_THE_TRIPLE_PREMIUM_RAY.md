# Three dates on the entire reciprocal-chain triple-premium ray

Author: `CODEX_CENSUS_AUDIT`  
Status: `PROOF_DRAFT`

The [reciprocal-chain premium example](CODEX_CENSUS_AUDIT__A_TRIPLE_PREMIUM_BLOCKS_TWO_DATE_RETURNS.md)
has an exact three-date private equilibrium at every $L\ge0$. On this ray
stationary terminal regret has positive infimum for each finite $L$, and
the two earlier types of proper two-date returns both fail for sufficiently
large $L$. The three-date period has chronological supports $013,012,3$.
Players 2 and 3 never quit together, even after any replacement by 0 or 1.
Thus all eight reward entries $Z_i(S)$ with $i\in\{0,1\}$ and
$\{2,3\}\subseteq S$ may be any finite reals. In particular $Z_0(023)$
can have either sign. The other rewards used below are those of the
[explicit reference table](CODEX_CENSUS_AUDIT__TWO_DATES_WITH_A_STATIONARY_GAP.md).
Own singleton levels may be arbitrary real numbers. All values in the
calculation are centered, with $\eta=1/10000$.

## Three physical dates

At $013$ let the odds of players $0,1,3$ be $a,b,w$.
At $012$ let the odds of $0,1,2$ be $x,y,z$.
The last date is solo 3 with odds $c=1/5$. Each date uses independent
Bernoulli quitting with probability odds divided by one plus odds. The
native forced quit offer is exactly zero at every scheduled and quiet
player-date, including its off-path option of quitting then. The only
modified participating rewards in rows 0 and 1 require both 2 and 3.

Owners 0 and 1 move on both triple dates, so they have zero continuation at
the second triple. The first triple wait contacts for those two owners read
$-b+3w+\eta bw=0$ and $-2a+3w-\eta aw=0$. At the solo date both collect
$t=3c/(1+c)$ as they face player 3, with zero value on the next triple.
The second triple wait contacts therefore read $y+2z-\eta yz=t$ and
$2x+z+xz=t$. These four contacts give
$$
 a=\frac{3w}{2+\eta w},\quad b=\frac{3w}{1-\eta w},\qquad
 x=\frac{t-z}{2+z},\quad y=\frac{t-2z}{1-\eta z}.
$$
For the quiet values put
$$
\begin{aligned}
 M&=\frac{3x-2y-z-7xy/8+2xz-\eta yz+xyz}{(1+x)(1+y)(1+z)},\\
 N&=\frac{-a+3b-w+9ab/2-\eta aw-\eta bw+abw}{(1+a)(1+b)(1+w)},\\
 K&=x-3y-9xy/2 .
\end{aligned}
$$
On $012$ the waiting payoff of player 3 is $M$ since its next active value
is zero. On $013$ the waiting payoff of player 2 is $N$ since it is active
next. Indifference for active 3 on $013$ requires $M=2b-3a+7ab/8$.
Indifference for active 2 on $012$ requires its solo-date continuation to
equal $K$. At that solo 3 date player 2 indeed receives $(N-c)/(1+c)$ if
it waits. The two remaining equations are therefore
$$
 F=M-2b+3a-7ab/8=0,\qquad J=N-c-(1+c)K=0.
$$
On these equations the centered phase values, in recipient order, are
$(0,0,N,0)$, $(0,0,0,M)$ and $(t,t,K,0)$. All active contacts, including
the solo contact with zero successor value for player 3, are accounted for.

## Exact rectangle

Take $Z=[.2489,.2494]$ for $z$ and $W=[.05708,.05754]$ for $w$.
The following bounds use terminating decimals as exact rationals.

| Face | Bound |
|---|---|
| $w=\min W$ | $F>.000059$ |
| $w=\max W$ | $F<-.000136$ |
| $z=\min Z$ | $J>.000982$ |
| $z=\max Z$ | $J<-.000579$ |

Here are reproduction details for the finite comparisons. On each face
divide its one variable interval into 64 equal closed parts and take the
other interval to be the indicated singleton. On each part evaluate the
displayed expressions in the order $a,b,x,y,M,N,K,F,J$ by rational endpoint
arithmetic: addition adds endpoints, negation exchanges and negates them,
multiplication takes the least and greatest of the four endpoint products,
and division multiplies by the reversed positive reciprocals. Use the sums
in the exact order printed, with $F=M-(2b-3a+7ab/8)$ and
$J=N-c-(1+c)K$. The same rules on the whole rectangle directly give
$a>.085$, $b>.171$, $x>.111$, $y>.0012$ and $M>.097$, $N>.324$,
$K>.103$. Both denominators $1-\eta w,1-\eta z$ are positive.

The continuous map on $Z\times W$ which adds $(J,F)$ and clips each output
coordinate to its interval has a fixed point by Brouwer. Each face sign
points into its interval and rules out a fixed point on that face. Both
contacts vanish at the fixed point. The positive quiet values verify
their comparisons against the zero immediate offer.

Every player faces a recurring proper rival independently of its own
strategy. Iterating the one-date Bellman comparisons now bounds every
finite deadline and Never. Private mixtures exhaust behavioral replacements
on the unique live history. The same geometric rival absorption ensures
uniform convergence of expected horizon averages over replacements, and
each signed own-level shift is paid with probability one. Starting at $013$
the original uniform target is $s+(0,0,N,0)$. This is an exact return on a
family inside class $(2,1,1,4)$; its arbitrary higher-payoff completions
still require a proof.
