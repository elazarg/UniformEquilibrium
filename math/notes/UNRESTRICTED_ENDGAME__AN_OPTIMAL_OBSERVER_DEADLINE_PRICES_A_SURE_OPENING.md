# An optimal observer deadline prices a sure opening

Fix a signed four-player quitting game and a designated observer $o$.
Suppose the other three owners have a behavioral profile in their
three-player game, conditional on the observer always waiting. Suppose
this profile delivers a signed uniform-equilibrium payoff in that game
with an arbitrarily small terminal error, and every unilateral core
replacement has finite expected time to absorption uniformly over
replacements, at each selected accuracy. It suffices, for instance, to
have one exact periodic equilibrium with geometric rival absorption.
On its live dates let $P_t$ denote the physical independent rival
product. Assume each player at these products has probability strictly
below one of quitting and the core eventually absorbs almost surely.

Independently, let $v$ be any product Nash response of the three
rivals conditional on a sure observer opening, with positive rival
blank probability. As usual $J_o(P)$ denotes the sum of the original
joining increments times the corresponding rival odds monomials at a
product with finite odds. The following comparisons are sufficient:
$$
                     J_o(P_t)\le J_o(v)
$$
on every date of each selected core profile. The full original game
then has a signed uniform-equilibrium payoff. No restriction is made
on any passive receipt of $o$, on its own level, or on its singleton
comparisons. The sign test on joins concerns the actual products;
one may choose a different response $v$ at each date provided it is
used at the sure opening for that date.

To prove this, fix an individual core profile, and let $V_t$ be the
supremum of the observer's original terminal return against its actual
tail beginning at date $t$. Every observer strategy is a private mixture
of pure deadlines and Never. Since the waiting core eventually absorbs,
the pure-deadline returns from the start converge to the return of
Never. If waiting is not a best reply, some finite optimal deadline
$T$ attains the supremum. The unconditional probability of reaching $T$
is positive since all products have positive blank probability. Its
immediate forced Quit is therefore weakly better than waiting one
step and taking an arbitrary reply at $T+1$. Put $H$ for the rival
blank probability at $T$. On every nonblank rival event the difference
between forced Quit and waiting is the corresponding joining increment.
On the blank event it is the original own singleton level $r_o(o)$ minus
the continuation cap. Dividing by $H>0$ gives the exact bound
$$
                    V_{T+1}-r_o(o)\le J_o(P_T) .
$$
This comparison uses the physical tail after the optimal date, so all
the observer's passive rewards on all nonblank rival events cancel.

Now either prescribe the original core with the observer waiting, when
this is a best reply, or prescribe the sure observer and Nash rivals
$v$ on date zero. In the latter case, on a refusal and rival blank
prescribe the actual core tail starting at $T+1$. The same comparison
at $v$ and the bound on $V_{T+1}$ ensure obedience of the sure observer.
Every rival's replacement terminates immediately against that sure
action. A refusing observer faces the subgame's actual tail, with finite
mean absorption under waiting; additional owner quits can only expedite
absorption. The first case inherits the core incentive bounds and
absorption estimates. Thus either branch has the uniform long-horizon
interpretation for its signed original opening payoff. With a sequence
of approximate core profiles, select a convergent subsequence of the
four opening payoffs and diagonalize to a single fixed full-game
target. A finite initial tail shift preserves finiteness of the
conditional expected absorption time, since reaching that date has
positive probability.

A sufficient condition independent of the particular core dates is a
bound on $J_o$ throughout their range of odds. The uniformly strict
finite-odds hypothesis is unnecessary: the argument uses only
pointwise finite odds, positive prefix reach and the stated absorption
requirements at each fixed accuracy. The proof also permits an error
$\epsilon$ in the bound on $J_o(P_t)$, adding at most $\epsilon$ to
the sure owner's original regret.

At the printed W1 terminal-hexagon benchmark, sure observer 0 may
force core rivals to quit and thus fail the positive-blank response
hypothesis. The separately known nonstationary child calendar there
uses its direct quiet guard. The comparison above is conditional; it
does not produce a rival response or a core calendar from the payoff
table in every game.
