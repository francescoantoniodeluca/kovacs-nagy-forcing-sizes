#let title = "The density of forcing sizes in binary affine spaces"
#let author = "Francesco Antonio De Luca"
#set document(title: title, author: author, description: "Preprint — Not peer reviewed. A proof of the Kovács–Nagy conjecture on forcing sizes.", date: none, keywords: ("binary affine spaces", "forcing sizes", "affine subspaces"))
#set page(paper: "a4", margin: (top: 24mm, bottom: 23mm, x: 26mm), numbering: "1")
#set text(lang: "en", font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: .65em)
#set heading(numbering: "1.")
#show math.equation.where(block: true): set block(above: .65em, below: .65em)
#let FF = math.bb("F")
#let HH = math.cal("H")
#let ZZ = math.bb("Z")
#let qed = h(1fr) + $square$
#align(center)[
  #text(size: 21pt, weight: "bold")[The density of forcing sizes\ in binary affine spaces]
  #v(9pt)
  #text(size: 13pt)[#author]\
  Independent Researcher, Italy\
  #v(4pt)
  _Preprint — Not peer reviewed_ · 1 December 2026
]
#v(8pt)
*Abstract.* A size $m$ forces $(k,t)$ if every $m$-point subset of a binary affine space meets some affine $k$-flat in exactly $t$ points. We prove that, for each fixed $k$ and admissible $t$, the proportion of forcing sizes tends to one as the ambient dimension grows. This proves the conjecture of Kovács and Nagy. We apply the Boolean limit-domain theorem of Candela, González-Sánchez and Szegedy. A missing pattern separates two closed colour supports in the limit domain, forcing the limiting density of an avoiding sequence to be dyadic.

= The forcing spectrum

Let $0 <= m <= 2^n$, $1 <= k <= n$ and $0 <= t <= 2^k$ be integers. A $k$-flat in $FF_2^n$ is a translate of a $k$-dimensional linear subspace. Write $E_(n) (k,t)$ for the sizes $m$ for which some set of size $m$ avoids intersection size $t$ on every $k$-flat. Kovács and Nagy [1, Definition 1.4] normalize the size of the complementary spectrum by $2^n$. Thus
$ rho(n,k,t) = (2^n+1-abs(E_(n) (k,t)))/2^n. $

*Theorem 1* (Kovács–Nagy, Conjecture 1.11). _For every fixed integer $k >= 1$ and integer $0 <= t <= 2^k$, one has $abs(E_(n) (k,t))=o(2^n)$ as $n$ tends to infinity. In particular $rho(n,k,t) -> 1$._

The quantifier over sets of a given size is universal. For example, when $k=1$ the line through any two distinct points consists of just those two points. Every nonempty proper subset therefore meets some line in exactly one point. The theorem concerns the same question for flats of every fixed dimension.

= An avoiding sequence in the limit domain

Suppose $S_j subset.eq FF_2^(n_j)$ avoids $(k,t)$, where $n_j -> infinity$ and $abs(S_j)/2^(n_j) -> alpha$. Pass to strictly increasing dimensions. To sample an affine map from $FF_2^r$, choose the base point and the $r$ directions independently and uniformly in the target. Record membership in $S_j$ at each vertex, including repeated images. When $r=k$, every fixed nonzero binary relation among the directions has probability $2^(-n_j)$. By the union bound the probability of a noninjective map is at most $(2^k-1)2^(-n_j)$. An injective map of weight $t$ would parametrize a forbidden flat. Every particular word of weight $t$ consequently has limiting probability zero.

There are only countably many words over all finite arities. Diagonal extraction makes every word probability converge on a single subsequence. To obtain sets indexed by every ambient dimension as required in [2], fill each gap by pulling back the earlier set along the coordinate projection. This projection sends the base and directions to independent uniform vectors, preserving every word probability. Values before the first retained dimension are immaterial. Every finite set of observations in the direct sum $FF_2^omega$ is supported on finitely many axes. Its law is a marginal of a full word law. On a finite alphabet convergence on the atoms implies the convergence in [2, Definition 7.3].

We use the numbering of the accepted manuscript of [2]. Its Theorem 1.8, applied to the two-point discrete space, gives a single Borel probability-valued function on $HH=product_(ell >= 1) ZZ_2^NN$, where $ZZ_2$ denotes the 2-adic integers. In block $ell$ the $j$th filtration subgroup has coordinates in $2^(max(0,j-ell)) ZZ_2$ [2, Definition 1.4]. In particular $HH_0=HH_1=HH$. Let $D_r$ be the compact group of its filtered $r$-cubes. Explicitly, set $C_j^0=HH_j$ and take $C_j^(r+1)$ to consist of pairs of faces $(a,b)$ with $a in C_j^r$ and $b-a in C_(j+1)^r$. Then $D_r=C_0^r$. Indeed, a cube in a filtered abelian group has the coefficient of each square-free vertex monomial of order $j$ in $HH_j$. Splitting the monomials at the last axis gives the stated recursion. In particular all configurations $(x+sum_i v_i h_i)_v$ with $x,h_i in HH$ belong to $D_r$, using integer coefficients $v_i in {0,1}$.

Let $g(x)$ be the probability of colour one at $x$, and write $p_1=g$, $p_0=1-g$. For every word $u$ on $r$ axes its limiting probability is
$ integral_(D_r) product_(v in {0,1}^r) p_(u(v))(c(v)) thin d c. $ <law>
Here $d c$ is normalized Haar measure. Formula (14) of [2, Definition 7.5] takes the conditional product over the observed vertices. By [2, Lemma 2.22] the infinite cube measure is group Haar measure. Restriction to $r$ axes is a continuous surjective homomorphism, since ignoring the other axes extends any filtered cube. Its pushforward is therefore Haar on $D_r$. The one-vertex formula gives $integral_(HH) g(x) thin d x=alpha$.

= A missing word separates the supports

Call either word on one vertex a flag. On $r+1$ axes a flag has a constant lower face and a flag on the upper face. There is a flag of every weight. If each face has $h$ vertices, use a zero lower face for $t<=h$ and a one lower face otherwise. Prescribe weight $t$ or $t-h$ on the upper face. Fix such a flag $u$ of weight $t$ on $k$ axes. Its integral in the preceding formula is zero.

Put $B_i={x:p_(i) (x)>0}$ and let $K_i$ be the support of Haar measure restricted to $B_i$. A shape on $r$ axes is a displacement tuple $s(v)=sum_i v_i h_i$.

*Lemma 2.* _Suppose $z in K_0 inter K_1$. Given a flag $w$, an open neighbourhood $V$ of $z$, and a neighbourhood of the zero displacement tuple, there is a shape $s$ in the latter neighbourhood for which a positive measure of bases $x in V$ satisfy $x+s(v) in B_(w(v))$ at every vertex._

_Proof._ For one vertex this is the definition of support. At the induction step the desired tuple is $(s,s+h)$. By continuity choose neighbourhoods of zero for $s$ and $h$ which together ensure that the joined tuple lies in the prescribed neighbourhood. Choose an open neighbourhood $U subset.eq V$ of $z$ with $U-U$ inside the neighbourhood for $h$. If the lower colour is $b$, put $B=U inter B_b$. This set has positive Haar measure. For all sufficiently small tuples $s$, the set $L=inter.big_v (B-s(v))$ has positive measure. At zero its measure is $abs(B)$, and the change is at most the sum of the $L^1$ translation differences of the indicator of $B$. Here $abs(dot)$ denotes Haar measure.

Apply the induction hypothesis to the upper flag in $U$, imposing this same smallness condition. For the resulting $s$ obtain a positive-measure set $T subset.eq U$ of upper bases. Fubini gives $integral abs(L inter (T-h)) thin d h=abs(L) abs(T)>0$. Choose $h$ with positive intersection. Since $s(0)=0$ gives $L subset.eq U$, this $h$ belongs to $U-U$. Each base in the intersection realizes the joined flag in the required sense. #qed

We claim that $K_0 inter K_1$ is empty. Otherwise apply Lemma 2 to $u$. For its fixed shape $s$, let $nu$ be the law on $D_k$ of $(x+s(v))_v$ for Haar $x in HH$. Each coordinate marginal is Haar. Write $W(c)=product_v p_(u(v))(c(v))$ and $A_0(z)=integral W(z+c) thin d nu(c)$ for $z in D_k$. Telescoping the product of factors in $[0,1]$ gives
$ abs(A_0(z)-A_0(z')) <= sum_v norm(p_(u(v))(dot+z(v))-p_(u(v))(dot+z'(v)))_(L^1(HH)). $
Translations are continuous in $L^1$ by approximation by continuous functions. Thus $A_0$ is continuous. Its Haar integral on $D_k$ is the zero integral of $W$, by Fubini and translation invariance. The integrands are bounded and measurable. Since $A_0>=0$ and Haar measure has full support, $A_0$ vanishes everywhere. Yet $A_0(0)>0$ because the product is positive on the positive-measure set of bases in Lemma 2.

The two closed supports cover $HH$, since $B_0 union B_1=HH$ and every nonempty open set has positive Haar measure. By second countability each restricted measure is concentrated on its support. Consequently $K_1$ is both open and closed, with $g=1_(K_1)$ almost everywhere. A clopen subset of this product is a finite union of basic residue cylinders, by compactness. Refining them to common powers of two on finitely many coordinates partitions $HH$ into $2^a$ cosets of equal mass for some $a>=0$. Thus $alpha=abs(K_1)$ is dyadic, including the empty and full cases.

_Proof of Theorem 1._ Mark $[m 2^(-n),(m+1)2^(-n))$ for each exceptional size $m$. Their union $U_n subset.eq [0,2]$ has length $2^(-n) abs(E_(n) (k,t))$. If $x$ belongs to infinitely many of these unions, choose the corresponding increasing dimensions and an avoiding set at each marked size. Their densities converge to $x$, which must therefore be dyadic. The limsup of the unions has measure zero. The unions of tails decrease to this limsup inside a finite-measure interval, so continuity from above gives $abs(U_n) -> 0$. The stated normalization yields the limit of $rho$. #qed

= Formal verification

The mathematical proof invokes the published representation theorem [2]. The accompanying Lean source proves the general implication from its Boolean representation property, called _SourceBoolean_, to the limit in Theorem 1. This premise asserts the existence of the Borel reader with the prescribed finite sampling laws. It is an explicit argument of the formal theorem. Independent formal proofs also establish the limit for all nine weights when $k=3$ and all seventeen weights when $k=4$ using only the standard Lean foundations. The supplement supplied here verifies the general implication; the two separate developments are outside its scope.

#heading(numbering: none)[Acknowledgment]
Artificial intelligence contributed to the mathematical research, the development and checking of proofs, the Lean formalization, programming and critical review. The author takes responsibility for the statements and proofs in this preprint.

#heading(numbering: none)[References]
\[1\] B. Kovács and Z. L. Nagy, Avoiding intersections of given size in finite affine spaces AG$(n,2)$. _Journal of Combinatorial Theory, Series A_ *209* (2025), 105959. #link("https://doi.org/10.1016/j.jcta.2024.105959")[doi:10.1016/j.jcta.2024.105959]. #link("https://arxiv.org/abs/2305.05632v3")[arXiv:2305.05632v3].

\[2\] P. Candela, D. González-Sánchez and B. Szegedy, On $FF_2^omega$-affine-exchangeable probability measures. _Studia Mathematica_ *279* (2024), 1–69. #link("https://doi.org/10.4064/sm230505-27-8")[doi:10.4064/sm230505-27-8]. #link("https://arxiv.org/abs/2203.08915v2")[arXiv:2203.08915v2].
