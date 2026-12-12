# Independent review of the all-roots test

**Pass** for [the W14 argument](../notes/ASTRA_FINITE_RETURN__ALL_CROSSING_ROOTS_AND_A_FOUR_CYCLE_OF_NEGATIVE_INDEX.md)
at SHA-256 `1a0d9c7ea14c9a6febd8263290daf7d83e1681f32f4c7f019d416acb078d814d`.
Ordinary mathematics only. No Lean checks ran.

The disjunction follows at the two distinct minima in the adjacent
transfer proof. At the second minimum **every** noncrossing root would
give another admissible image with strictly lower H. For the full
block a crossing input is $-F(v)$ under the full-support hypothesis.
The strict positive component of F excludes the first case. The
derivative of the clipped residual at a root in the second case has
positive diagonal multipliers on either side of the stated Jacobian,
since the term differentiating the blank factor is multiplied by zero.
Regular roots on a compact zero set are finite. The degree count
therefore contradicts exclusively negative determinants.

The displayed G has row sums $(10,10,200,10)$. The only possibly
positive singleton offer is against the next player, and it is indeed
positive. All others are negative. This forces full support, and the
odds bounds follow from the two-rival term involving the next actor
and one further actor in the same row. Every actor can be used as
the further actor in some row. The upper bound $.01$ for each
off-diagonal correction gives strict row dominance after the odd
permutation, with positive diagonal. The no-sure argument holds also
at several sure hazards, since all coalitions involving the fixed
sure rival yield strictly positive wait difference except for its
predecessor's singleton comparison. The indicated common-odds formula
has $Q_i(u)=-f(h/10)$ and $Q_i(q)>0$, including the smallest row
sum 10. Each punishment is bounded above as claimed by making all
three rivals sure. These are genuine adjacent rows in the permitted
range for every block at once.

## Stronger determinant bound

Independently of the local box, $\det F'(v)<0$ for all nonnegative
odds. The author found a parallel rank-two argument. Here is my
version, allowing any skew-symmetric A with a nonnegative kernel
vector having at least two positive entries. Write
$$
 F_i(v)=\prod_{j\ne i}(1+v_j)-1+(Av)_i.
$$
At W14, $(Av)_i=2001(v_{\rm prev}-v_{\rm next})$. Put
$a_i=1+v_i$, $m=\prod_i a_i$ and $C=\operatorname{diag}(a)A\operatorname{diag}(a)/m$.
Then
$$
 \operatorname{diag}(a)F'(v)\operatorname{diag}(a)/m
 =\mathbf1\mathbf1^T-I+C .
$$
The determinant of $I-C$ is positive by homotopy from the identity,
since skew symmetry prevents singularity. With
$z=(I-C)^{-1}\mathbf1$, the determinant in the display equals
$\det(I-C)(1-\mathbf1^Tz)$ by the rank-one determinant formula in
dimension four. Now $\mathbf1^Tz=\|z\|^2$. For a nonnegative kernel
vector b as specified, $k=\operatorname{diag}(a)^{-1}b$ is in the
kernel of C. Hence $k^Tz=k^T\mathbf1>\|k\|$ and $\|z\|>1$.
This proves the strict sign. A strictly positive kernel vector also
gives $b^TF(v)>0$ at every nonzero v by skew symmetry. Consequently
the W14 proof works already for all nonnegative B with zero offers
on the corresponding larger sets permitted. This last improvement
uses no assumption of bounded odds.

## Open determinant region and simultaneous witnesses

**Pass** for the two new sections at SHA-256
`ed6473638be09b9b89121895c5d77efe8b009866f3e009c9b6f8039c2298b3a2`.
Every off-diagonal Jacobian entry omits both its own row variable and
the differentiated variable. Every contributing determinant permutation
therefore omits each variable twice, leaving individual degree at most
two. In the orthogonal basis used by the author the repeated-sum pair
vectors span the kernel of C, while the difference pair vectors carry
a skew block of determinant four. Direct evaluation of the compressed
symmetric matrix gives the two diagonal products and the half product
of sums in the text. The determinant formula follows. The term $4R$
subtracts exactly the unique monomial containing all four variables
in the product of squared sums. The $-3R^2$ term is then strictly
negative on all 81 coefficients after substitution, as also found by
direct permutation expansion.

The three nonempty rival sets without next consist of two singletons
and one pair. The hypotheses bound precisely these three participating
offers above by zero. The other offers may be arbitrary after their
passive counterparts are linked by the specified differences. The
map from raw rewards to singleton entries, differences and remaining
sixteen offers is an invertible linear change of variables. Thus the
strict version has the stated full dimension. The no-sure argument
uses only the signs, which are open inequalities.

At odds one the common numerator is exactly $-8M f(1/2)$, and the
coefficient of the freely large sum in the numerator at odds one half
is $1/4-1/8=1/8$. The sure-triple upper bound on punishment tends
to negative infinity. The implicit function step keeps u fixed and
solves for the second odds at the moved first output. All relevant
signs and strict lower-box inequalities persist. This verifies the
advertised simultaneous adjacent witnesses.
