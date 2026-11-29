# Positive joining offers on the quiet date of a two-pair equilibrium

A raw reward class allows a player to gain a positive amount over its singleton by quitting on a date assigned to the other pair. The bound uses both the payoff for waiting through that date and the payoff guaranteed by the neighboring date at which its own mate may act. This gives, at every hard W14 singleton matrix with some positive own level, an open family with a proper exact period-two equilibrium, a positive lower bound on every stationary profile's regret, no sure opening, and compulsory joint exits. All three possible matchings fail the older requirement that every quiet joining offer be nonpositive in centered units. The result is ordinary mathematics. Arbitrary higher completions of W14 remain open.

## Two raw tests for a general matching

Fix any four-player singleton matrix and a partition into two pairs. Use $Z_i(S)=r_i(S)-r_i(i)$, let $n(i)$ be the mate, and let $B_i$ be the other pair. Put

$$G_{ij}=Z_i(j),\qquad \Pi_i=Z_i(i n(i)),\qquad c_i=\Pi_i-G_{i,n(i)}.$$

**First test.** Assume $c_i\ge0$ for all four players. For each $i$ there may be a different $0\le\theta_i\le1$. Require

$$(1-\theta_i)c_i\ge\theta_i(-\Pi_i)_+,\qquad Z_i(T+i)\le\theta_i Z_i(T)\quad(\varnothing\ne T\subseteq B_i). \tag{1}$$

Then the original game has a uniform-equilibrium payoff for arbitrary signed own levels. With $c_i>0$ and the hard $R_0$, degree-one singleton conditions, the proof gives an exact period-two calendar of proper hazards with at least two active participants. Some players may have zero hazards throughout.

**Second test.** With $c_i>0$, let $z=(z_j,z_k)$ range over the closed unit square of hazards for $B_i=\{j,k\}$. On this one physical row put $H=\Pr(T=\varnothing)$, $P=\sum_{T\ne\varnothing}\Pr(T) Z_i(T)$ and $Q=\sum_{T\ne\varnothing}\Pr(T)Z_i(T+i)$ for the independent random opponent set. Instead of (1), for each $i$ it suffices that every $z$ with $Q>0$ satisfy

$$P\ge Q+ H(-\Pi_i)_+\frac{Q}{c_i+Q}. \tag{2}$$

This is a finite real-algebraic condition in two variables per row. For $\Pi_i\ge0$, it is equivalent to existence of some $\theta_i\in[0,1]$ with the three inequalities in (1). Indeed conditional on a nonempty opposing exit, the probabilities of $j,k,jk$ cover the interior of the probability simplex. For desired weights $(s,t,w)\gg0$, use opponent odds $w/t,w/s$ and normalize on nonempty exits. The boundary follows by continuity. Thus (2) says that for every convex combination of the three payoff pairs, $Q\le\max(0,P)$. Finite minimax between those three points and $\theta\in[0,1]$ gives exactly the simultaneous inequalities $Q_T\le\theta P_T$. Both (1) and (2) use only the three opposite-set comparisons in each row together with its mate payoffs. Other higher rewards are unrestricted.

## Original construction and the two lower bounds

Under the strict increments and the hard singleton conditions, Sections 2 and 3 of the [complementary-odds producer](../exports/TWO_PAIR_JOIN_CAP_UNIFORM_EQUILIBRIUM.md) construct a nonzero proper restricted two-phase root. Its construction and the exclusion of singleton supports use no quiet joining rewards. Each owner has a rival with positive hazard, so after unilateral deletion rival absorption is geometric per period. Let $x\ge0$ denote its mate's odds on the date assigned to its own pair. Let $U$ be the actual assigned centered value at its own date and $W$ the value on the quiet date. The restricted equations, including the explicit nonnegative corrections for a quiet owner with zero own hazard, give

$$ U\ge \Pi_i x/(1+x),\qquad W\ge c_i x,\qquad W=P+H U.$$

Consequently the unrestricted option to quit on the other date loses whenever (1) holds. In detail,

$$W\ge (1-\theta_i)c_i x+\theta_i[P+H\Pi_i x/(1+x)]\ge\theta_i P\ge Q.$$

The second inequality uses $H/(1+x)\le1$ when $\Pi_i<0$ and the given raw bound. Condition (2) gives the same comparison directly. If $Q\le0$, $W\ge0$ suffices. If $Q>0$ and $x\ge Q/c_i$, use $W\ge c_i x$. Otherwise $W\ge P-H(-\Pi_i)_+Q/(c_i+Q)\ge Q$. In fact (2) is necessary for the two displayed lower bounds alone, when the unknown mate odds may be any nonnegative number independently of the opposite row. If $\Pi_i\ge0$ take $x=0$ to see this; if $\Pi_i<0$ and (2) fails strictly, take $x$ just below $Q/c_i$. No claim treats this free choice of $x$ as necessary at an actual restricted root.

The scheduled endpoint comparisons already hold at the source. The new inequalities verify the additional action, so geometric rival absorption lifts the two phases to unrestricted behavioral equilibrium and the uniform payoff. If the hard singleton tests fail the existing original result supplies existence. To obtain weak $c_i$ in (1), increase the four scheduled pair participant entries by the same $\epsilon>0$ in their own rows only. These changes preserve (1), and the strict theorem at every $\epsilon$ passes to the original table by reward closure. This step gives existence; no period-two attainment is asserted on a weak boundary.

For a negative scheduled reward (2) can strictly improve the simple multiplier. For example in one row require $c_i=1$, $\Pi_i=-1$, both opposite singletons to pay one passively and zero on joining, and the opposite pair to pay one either way. Any multiplier fitting the pair would have to be one, whereas (1) requires it at most $1/2$. Under independent opposite hazards $z,t$, $Q=zt$, $P=1-H$ and $P-Q=z(1-t)+t(1-z)\ge H Q/(1+Q)$, as $H=(1-z)(1-t)$. Thus (2) holds on the full square. The example demonstrates strictness of the row test and can be combined with rows satisfying (1).

## Proper periodic play with positive quiet offers at every hard W14 matrix

Use printed W14 labels with mutually negative pairs $P=01$ and $O=23$; both observers in $O$ receive positive singleton rewards from both $P$ players. Fix any hard magnitudes in this sign pattern and any own levels with at least one positive. The [fixed-singleton construction](../revisit/WHEN_SINGLETON_PAYOFFS_CAN_REQUIRE_NONSTATIONARITY_AND_COLLISIONS.md) supplies a completion with all participating nonsingleton native awards zero, strictly positive stationary regret infimum, and a positive collision atom in every sufficiently accurate profile. At this center every player can secure its own level immediately. A sure Nash row with any possible physical refusal continuation would therefore be a zero-default nonblank solution of its excluded passive comparison field. The sure-row and stationary exclusions and the compulsory collision bound persist on a sufficiently small neighborhood by the [sure-face and restart argument](ASTRA_ARM_SEAM__A_POSITIVE_PHYSICAL_PRICE_WITHOUT_ANY_STATIONARY_RETURN.md).

Keep the singleton entries and the passive nonsingleton entries fixed. Let $s>0$ be the least of the four positive observer-to-core singleton comparisons. Choose $0<\epsilon<1$ small and $\delta=\epsilon s/2$. Give every owner its scheduled centered participating reward $\Pi_i=\delta$. For each $i$ and nonempty $T\subseteq B_i$ set its quiet-date joining reward $Z_i(T+i)=\epsilon Z_i(T)-\delta$. These are distinct participant coordinates within each recipient row. Keep the other participating coordinates near their old values. For $\epsilon$ sufficiently small the three robust exclusions from the preceding paragraph still hold, including when the chosen passive levels are large. Condition (1) holds with $\theta_i=\epsilon$ and strict quiet-reward inequalities. Every scheduled increment is strictly positive by internal hostility. All statements hold in a full-dimensional open neighborhood of this table.

In each observer's row its two pair joining awards against the different core owners are now strictly positive. On any matching at least one of those core owners is opposite the observer. Thus no matching can meet the older raw nonpositive joining cap. The original proper period-two equilibrium is supplied by the construction above, even though no sure opening and no stationary approximation suffice. This is a family of open sets at arbitrary hard W14 magnitudes. The stronger inequalities (2) also require only the actual raw table; the remaining class-wide issue is the possibility that a positive off-phase offer exceeds both lower bounds at every restricted root, or that no matching has the necessary domestic increments.
