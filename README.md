# The density of forcing sizes in binary affine spaces

**Francesco Antonio De Luca** · Independent Researcher, Italy  
**Preprint — Not peer reviewed** · 1 December 2026 · Version 1.0.0

How much can the **size** of a set tell us about the patterns it must contain? Mark five of the eight corners of a cube. Wherever the marks go, there is a binary line with exactly one marked point: take a marked corner and an unmarked corner. For planes and higher-dimensional flats, choosing two corners no longer settles the question.

[Read the paper (PDF)](paper/preprint.pdf) · [Check the formal result](VERIFICATION.md) · [Citation](CITATION.cff)

## Points, flats and intersections

A point of the binary affine space $\mathbb F_2^n$ is a string of $n$ bits. Coordinates add modulo two. A $k$-flat consists of a base point and all the points obtained by adding any subset of $k$ linearly independent directions. It has exactly $2^k$ points. A binary line therefore has two points, and a binary plane has four.

![Two drawings of the same eight-point binary cube. The three marked vertices are 000, 100 and 111. The plane z=0 contains two marks. The plane x+y=1 contains one.](figures/binary-planes.svg)

The diamonds mark the same set in both drawings. The shaded parallelograms identify the four vertices of each plane. In the right-hand drawing the plane consists of **010, 011, 100 and 101**. Only 100 is marked. The faces and edges are drawn to help read the bit coordinates; the mathematical space consists of the eight vertices.

## When does a size force a pattern?

Fix a dimension $k$ and a target count $t$. A size $m$ **forces** $(k,t)$ if **every** $m$-point set admits **some** $k$-flat meeting it in exactly $t$ points. The flat may depend on the set. A single arrangement that avoids the count on every flat makes that size exceptional.

![For eight points and a binary line, sizes 1 through 7 force an intersection of size one. Sizes 0 and 8 are exceptional.](figures/forcing-sizes.svg)

For $(k,t)=(1,1)$ the two-colour argument works in every dimension $n\ge1$. Exactly $2^n-1$ sizes force the pattern. With the authors’ normalization the spectrum density is $(2^n-1)/2^n$, which tends to one. The two plane drawings illustrate individual intersections; establishing that a **size** forces a plane pattern requires the universal quantifier above.

## The conjecture and the result

Benedek Kovács and Zoltán Lóránt Nagy posed the conjecture in a preprint first posted in May 2023. It appears as Conjecture 1.11 in their 2025 journal article. For fixed $k\ge1$ and $0\le t\le2^k$, let $E_n(k,t)$ be the set of exceptional sizes among $0,1,\ldots,2^n$. The preprint in this repository proves

$$
\lim_{n\to\infty}\frac{|E_n(k,t)|}{2^n}=0.
$$

Thus knowing the size alone guarantees the required intersection for an asymptotically full proportion of sizes, regardless of how the points are arranged. The theorem supplies a qualitative limit for each fixed pair. It does not specify how large $n$ must be for a given accuracy. [Original conjecture](https://arxiv.org/abs/2305.05632v3) · [Journal article](https://doi.org/10.1016/j.jcta.2024.105959)

## What is formally verified?

| Result | Scope |
|---|---|
| General theorem on paper | The proof invokes the published limit-domain theorem of Candela, González-Sánchez and Szegedy for a two-colour alphabet. [Source theorem](https://arxiv.org/abs/2203.08915v2) |
| General implication in Lean | For every admissible pair $(k,t)$, the forcing limit follows from the explicitly stated Boolean representation property, `SourceBoolean`. This is the theorem reproduced by this repository. |
| Separate unconditional Lean results | For $k=3$ all nine weights, and for $k=4$ all seventeen weights, have formal proofs without the representation premise. Their separate proofs are outside this supplement. |

The supplied checker compiles the source in a fresh directory, replays its module through the Lean kernel, checks the theorem against an explicit signature, and checks the reported kernel axioms. The verification instructions give the pinned dependencies and the expected output. [Verification instructions](VERIFICATION.md)

## Citation and reuse

[Archived preprint, version 1.0.0](https://doi.org/10.5281/zenodo.24704093). The manuscript, original figures and README are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The original Lean source, verification script, VERIFICATION.md and build configuration are available under the [MIT License](LICENSES/MIT.txt). Font notices accompany the paper.

## Acknowledgment

Artificial intelligence contributed to the mathematical research, the development and checking of proofs, the Lean formalization, programming and critical review. The author takes responsibility for the statements and proofs in this preprint.
