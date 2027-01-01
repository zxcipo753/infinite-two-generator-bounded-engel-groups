# Why the Engel bound can be kept fixed

This guide follows [the paper](main.pdf) and its [LaTeX source](main.tex). All section and equation numbers below refer to the paper.

## Reading the formalization alongside the proof

The accompanying Lean 4 archive (`engel-groups-prime-exponent-lean4.tar.gz`) formalizes all 23 numbered theorems, propositions, lemmas, and corollaries of the paper (including Theorem 1.1, Corollary 1.2, Theorem 2.1, the cone-quotient and tower constructions, the reversal bounds, and Corollary 11.2, without assuming `WilsonFG`), together with additional unnumbered consequences from Section 11.3 documented separately in `SCOPE.md`. Exact declaration names, hypotheses, and elaborated types are indexed in `SCOPE.md` and `verification.json` inside the archive.

## Which problem the construction addresses

The required quantifiers are one fixed integer n, followed by all pairs in a single infinite finitely generated group. Arbitrarily long survival of a commutator in a succession of different groups would not decide this. A nontrivial periodic Engel orbit would contradict the law. The construction makes every orbit reach its target in bounded time while allowing the quotient stage needed for a particular pair to depend on the pair.

The group in the theorem has the usual two-generator presentation with all p-th powers and all values of one Engel word as relators. To prove it infinite, Section 11 produces an infinite quotient of that presentation. The parameter comparison in Section 2.3 permits the same Engel index for all primes above a fixed threshold.

A lower central series calculation alone cannot detect the example. A finitely generated residually nilpotent group satisfying a fixed Engel law is nilpotent by the theorem of Wilson recalled in [Traustason, Theorem 3.2](https://purehost.bath.ac.uk/ws/portalfiles/portal/270560/paper27.pdf). Section 11.1 describes the simple section obtained from the finite residual. Section 11.2 uses the common index across different primes to give a torsion-free counterexample as well.

## Why the finite quotients have to remember conjugations

Write W₀ = b and Wᵢ₊₁ = Wᵢ a Wᵢ⁻¹. The useful finite quotient is imposed far along this orbit. Making the original two generators generate a finite subgroup would lose the intended infinite group immediately.

Three features of the construction interact.

* **The finite subgroup along the bridge.** Short movements on an edge detect a finite subgroup F. Testing its elements along successive turns gives domains K_r(F). A descending chain in a finite group eventually stops, but its length could depend on F. One cannot assume that F generates a finite group together with either of the two letters. Sections 4.2–4.3 give a bound 3c independent of F. The finite model only needs to preserve the marks of each of four position classes injectively. The common endpoint class LS lets one concatenate the recovered partial conjugations. In particular a and W_{m−1} act identically on K. This supplies a conjugation taking the first cyclic factor to the second while fixing K pointwise.
* **The local finite quotient.** In a pair stabilizer K ⋊ U the old finite subgroups lie in conjugates of two specified subgroups, called ports. Identifying the two generators of U gives a retraction that acts on each port by a conjugation. It may identify elements from different ports. Section 3.3 proves the stronger transport assertion needed at an exit from a cone. When two old lifts have equal images, the prescribed element-by-element identification is realized by a single conjugation upstairs.
* **Passing a cone.** Separating short reduced words from the identity alone is insufficient. The cyclic coefficient in Section 3.1 separates a short cyclically reduced word from every conjugate coordinate subgroup. Consequently at a cone exit neither a small lift of a marked generator nor a product of two of them can be a translation if their images belong to one port. The tree of the free product then puts all exit lifts in one finite subgroup. Section 6.1 can transport a whole table. This is the input to the four-class argument at the next stage.

This order matters. Sections 3–5 use the history through the current group. Sections 7–8 use that history to prepare the **input** to Section 6. Only after those input conditions hold does Section 6 supply the history for the next group.

## Why the geometric pieces can be filled simultaneously

Two long paths constructed from the same word can coincide for many short edges. A word-length test would allow unintended large overlaps. Section 7.4 compares turns in actual distance coordinates. Reflection at a long-edge endpoint would send two opposite signs to two identical oriented subpaths if the center missed the required grid. The result would reverse a long interval, forbidden by the square displacement bound (15).

The comparison in both directions leaves spacing ratios near one or two after ordering the lengths. For example, doubling the initial bridge replaces b by W₁(a,b), so the later factor W_m(a,b) becomes W_{m+1}(a,b), already in the group generated by a and W_m. Strict containment is therefore a possibility the selection must handle. Equation (21) fixes the phase. Matched turns differ by an element moving both endpoints of a long edge very little. The endpoint test puts that element in K, giving actual containment. Inclusion-maximal subgroups can therefore be used. Every omitted candidate still maps into a finite group of class at most c.

There is an additional issue for the full stabilizer of a piece. Equality of a conjugated subgroup with the original would only show normalization. For equal spacings the phase agrees modulo **256** grid units. This matches the two endpoint types of a directed edge. Applying the endpoint test to the resulting translated edge proves the required membership in Section 8.1.

## Why short moves stay controllable

The base before coning and the cone space have very different metrics. A displacement of size b in the cone space can correspond to a displacement exponential in b in the base. Using this estimate to control the width of translation axes would enlarge the required Engel index.

Section 6.2 instead follows a short chain in the cone space and replaces its steps by geodesics of the base. The entire base chord is still close to its starting point **in the cone metric**. This gives control of the projection to an axis and of a simultaneous small-movement point for an old finite group. In turn (13) can have an error independent of the cone radius. The exceptional case (14) records a unique fixed apex.

## Why a string of reversals stops

When both translations have length t and their axes have projection length q, a large q loses about t in the next step. A small q opens a growing gap that subsequently more than doubles each step. At q close to t the next two axes may follow one another in reverse for a long distance. The uniform bound (15) alone is too weak here, since the cone radius can exceed t.

Sections 6.2 and 9 use a finer alternative. Any sufficiently accurate exchange of distant endpoints is by a new element with a unique apex. Exchanges on sufficiently long overlapping intervals have the same apex. A reversal reaching almost 2t would give two such exchanges differing by a translation. A sequence remaining near t would give eight aligned exchanges in the same finite stabilizer Q.

For hᵢ₊₁ = hᵢ a hᵢ⁻¹ put sᵢ = a^(i+1) hᵢ a^(1−i). The identity

    sᵢ₊₂ sᵢ = a (sᵢ₊₁ sᵢ) a⁻¹

places sᵢ₊₁ sᵢ in Q ∩ a⁻¹Qa and sᵢ₊₂ sᵢ in Q ∩ aQa⁻¹ for each i from 0 to 5. Both intersections are old. Equation (2) puts s₁ through s₅ into the subgroup generated by these intersections. If the two cyclic images of the intersections commute, the centralizer calculation forces an old rotation. Otherwise the class-two calculation forces one of the cyclic products to vanish already before taking the class-two quotient, again giving an old rotation. Either contradicts the geometric conclusion that all eight are new.

## Why the index does not accumulate

At low energy the consecutive pairs lift along joining geodesics by uniqueness, so the recurrence holds literally upstairs. A translation lift exits the bounded energy range within a fixed number of steps by Section 10. For a long translation, the initial projection span costs at most a fixed multiple of c³ steps. The subsequent growth of the gap costs only a logarithm of the energy bound. A lifted torsion pair with large initial energy also exits by (9).

The remaining case is a short torsion pair one stage earlier, with its initial conjugacy preserved. The induction hypothesis returns the equality at the **same index**. This last branch pays no extra iteration for a passage to an earlier group. With the Section 2 parameters $C_0 = 2^{10^{20}}$ and $R_0 = c C_0$, the resulting bound $n = 4 R_0 + m + c + 2 < 8 c C_0$ lies strictly below the fixed index $n_\star = 2^{10^{36}}$.

Finally, if the limit were finite, its kernel on the two fixed generators would be finitely normally generated. All those normal generators would occur by one finite stage, which would then be finite. Section 6.3 excludes this at each stage independently of the eventual word law. Section 11 also exhibits infinitely many distinct conjugacy classes, one from each nonempty ordinary filling after the initial step. The marked lifting property keeps them distinct in the limit.
