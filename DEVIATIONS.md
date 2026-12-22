# Deviations of the formalisation from the paper

This document lists every respect in which the Lean statements and the Lean arguments of this
repository differ from the paper *Lions' maximal regularity problem for divergence-form
differential operators: failure at the ½-Hölder endpoint* (L. Niebel, arXiv:2608.11194v2).  The
paper is cited by its printed numbers and its LaTeX labels (`thm:main`, `eq:reciprocal-sums`,
…).  Lean names are given without the `LionsC12.` namespace prefix where this is unambiguous;
the definitions of the statement layer live in the namespace `LionsC12Challenge`.  Every file
path is relative to the repository root.

**How to read an entry.**  Each entry has an identifier (A1, B3, C3.2, …), a title and the paper
label(s) concerned, then **Paper:** what the paper states or does, **Lean:** what the
formalisation states or does, and **Effect:** one of

* **stronger** — the Lean statement implies the paper's (more clauses, weaker hypotheses, an
  explicit value where the paper asserts existence);
* **weaker** / **narrower** — the Lean statement proves less, or for a smaller class;
* **different form** — an equivalent formulation, or the same words read in a different model;
* **different route** — the same statement, proved by a different argument;
* **not formalised** — no Lean counterpart;
* **choice** — the Lean fixes something the paper leaves free.

Part A lists the conventions that affect how *every* statement is read.  Part B goes through
Theorem 1.1 and Corollary 1.2 clause by clause, in the form of the Challenge statement.  Part C
goes through Sections 2–7.  Part D lists what is not formalised.  Part E lists material of the
formalisation that the paper does not contain.  A statement of the paper with no entry here is
formalised as stated, up to the conventions of Part A.  The blueprint repeats each deviation in
a paragraph **Lean form** after the node concerned.

## Part A. Standing conventions

**A1. The Sobolev spaces** (§1, the spaces `H`, `V`, `V'`; Corollary 1.2, `H_Ω`, `V_Ω`, `V_Ω'`).
*Paper:* `V = H¹₀((0,π);ℂ)`, `V' = H⁻¹((0,π);ℂ)` the anti-dual, and the same on `Ω ⊆ ℝ^d`.
*Lean:* Mathlib has no Sobolev spaces.  `H10 U` (`LionsC12/Paper/Statement.lean`) is the closure
in `WithLp 2 (L2 U × L2 U)` of the graphs `(φ, φ')` of `φ ∈ C¹_c(ℝ;ℂ)` with `tsupport φ ⊆ U`
(Brezis' definition of `H¹₀`); `H10Ω d Ω` is the same with `(φ, ∇φ) ∈ L²(Ω;ℂ) × L²(Ω;ℂ^d)`.  The
norm is the graph norm `(‖v‖²_H + ‖∂ₓv‖²_H)^{1/2}`, whereas the paper normalises
`‖v‖_V = ‖∂ₓv‖_H` on `(0,π)`.  By Poincaré's inequality the two are equivalent,
`‖∂ₓv‖² ≤ ‖v‖²_V ≤ (1 + π²)‖∂ₓv‖²` (`norm_val_le_pi_mul_norm_dx`, `norm_sq_H10_le`,
`LionsC12/Interval/Dual.lean`), so no space, topology or statement up to constants changes; the graph
norm is used because it also serves on `ℝ` and `ℝ^d`.  `Hm1 U = H10 U →L⋆[ℂ] ℂ` is the anti-dual
with the operator norm, and `H ↪ V'` is `h ↦ ⟨h, ·⟩_H`.  The equivalence with the definitions
through weak derivatives is formalised, for `U ⊆ ℝ` and `Ω ⊆ ℝ^d` open, in
`LionsC12/Spaces/Sobolev.lean` and `LionsC12/Domains/Sobolev.lean`, and is not used by the main
theorems: `W12Graph U` (`W12ΩGraph d Ω`) is the closed subspace of `L² × L²` of the pairs `(v, g)`
with `g` the weak derivative (gradient) of `v`, tested against real `C_c^∞` functions, that is
`W^{1,2}` with its norm; `H10Graph U ≤ W12Graph U` (`H10Graph_le_W12Graph`), and `H10Graph U` is the
closure of the graphs of the `C_c^∞(U)` functions (`H10Graph_eq_closure_smoothGraph`), so that the
isometric inclusion `H10 U ↪ W12Graph U` has for range the closure of `C_c^∞(U)` in `W^{1,2}(U)`
(`range_H10toW12`), the textbook `H¹₀(U)`; the same on `Ω` (`H10ΩGraph_le_W12ΩGraph`,
`H10ΩGraph_eq_closure_smoothGraphΩ`, `range_H10ΩtoW12Ω`).  *Effect:* different form.  `H10 U` is a
type synonym of a submodule with its instances declared explicitly, because Mathlib's instance
search for the anti-dual of a submodule does not terminate.

**A2. Bochner spaces and time regularity** (Theorem 1.1, Corollary 1.2).
*Paper:* `C([0,1];X)`, `C¹([0,1];X)`, `L^p(0,1;X)`, `W^{1,1}(0,1;H)`.
*Lean:* `ContinuousOn · (Icc 0 1)`; `C¹([0,1];V')` is a derivative `u'` continuous on `[0,1]` with
`HasDerivWithinAt · (u' t) (Icc 0 1) t` at every `t ∈ [0,1]`; `L^p(0,1;X)` is
`MemLp · p (volume.restrict (Ioo 0 1))` (Mathlib's Bochner spaces); `W^{1,1}(0,1;H)` is
integrability on `(0,1)` together with an integrable distributional derivative.  The distributional
derivative `HasWeakDeriv u g` is tested against real `φ ∈ C^∞_c(ℝ)` with `tsupport φ ⊆ (0,1)`.
*Effect:* different form.

**A3. Lions solutions** (Theorem 1.1: "the unique Lions variational solution").
*Paper:* the solution in `W(0,1) = L²(0,1;V) ∩ H¹(0,1;V')` with zero initial value, by Lions'
theorem.
*Lean:* `IsLionsSolution U 𝔞 f w`: `w ∈ L²(0,1;V)`, a `V'`-valued distributional derivative
`w' ∈ L²(0,1;V')` of `t ↦ w(t) ∈ V'`, the equation `w'(t) + 𝒜(t)w(t) = f(t)` in `V'` for almost
every `t`, and a representative `w₀`, continuous on `[0,1]` into `V'` and equal to `w` almost
everywhere, with `w₀(0) = 0`.  The paper's initial condition refers to the continuous
`H`-valued representative of `w ∈ W(0,1)`; its image in `V'` is the continuous `V'`-valued
representative, so the two conditions agree.  *Effect:* different form.

**A4. Negative clauses** (Theorem 1.1: `∂ₜu ∉ L²(0,1;H)`, `A_H(·)u(·) ∉ L²(0,1;H)`).
*Lean:* "`∂ₜu ∉ L²(0,1;H)`" is: no `g ∈ L²(0,1;H)` satisfies `u'(t) = g(t)` in `V'` for almost
every `t`.  "`A_H(·)u(·) ∉ L²`" is asserted of *every* `g` with `𝒜(t)u(t) = g(t)` in `V'` for all
`t ∈ [0,1]`.  These formulations do not depend on a choice of representative.  *Effect:* different
form.

**A5. Real-valuedness.**  *Lean:* an element of `L²(U;ℂ)` is real-valued if its imaginary part
vanishes almost everywhere; the coefficients are real functions.  *Effect:* different form.

**A6. The `C^{0,1/2}` norm** (Theorem 1.1, Corollary 1.2).
*Paper:* `‖𝔞 − 1‖_{C^{0,1/2}([0,1];L^∞)} < δ`.
*Lean:* the norm is `sup_t ‖g(t)‖ + sup_{s≠t} ‖g(t) − g(s)‖/|t − s|^{1/2}`; the clause is the
existence of bounds `A ≥ 0` for the first and `B ≥ 0` for the second supremum with `A + B < δ`.  `L^∞`
norms are `eLpNorm · ∞` with respect to `volume.restrict (Ioo 0 π)` (resp. `Ω`).  Membership in
`C^{0,α}` is the existence of a constant `C` with `‖g(t) − g(s)‖ ≤ C|t − s|^α` on `[0,1]`.
*Effect:* different form.

**A7. Coefficients.**  *Lean:* the coefficient is a function `ℝ → ℝ → ℝ` of `(t,x)`, jointly
measurable, and bounded and uniformly elliptic at *every* point.  *Effect:* stronger.

**A8. The cutoffs** (Sections 3, 4: `η`, `ρ`).  *Lean:* the two cutoffs are the fields of the
structure `Cutoffs` (`LionsC12/Construction/Defs.lean`) with the properties the proofs use; the
theorems hold for every `D : Cutoffs`, and `Cutoffs.nonempty` (`LionsC12/Construction/Cutoffs.lean`)
constructs one from Mathlib's smooth bump functions.  Theorem 1.1 uses
`Classical.choice Cutoffs.nonempty`.  *Effect:* choice.

**A9. Lions' theorem** (Theorem 1.1, Corollary 1.2: "Lions' theorem identifies `u`").
*Paper:* uniqueness by Lions' theorem, under uniform coercivity.
*Lean:* uniqueness is proved directly for every Lions solution, by realification of the complex
Gelfand triple and the Lions–Magenes energy identity (`IsLionsSol.ae_eq`,
`LionsC12/Lions/Complex.lean`), under the hypotheses that the coefficient is measurable, bounded
and *non-negative* (`isLionsSolution_unique`, `isLionsSolutionΩ_unique`).  Existence is not
needed: the solution is exhibited.  *Effect:* stronger (weaker hypotheses for uniqueness).

## Part B. Theorem 1.1 and Corollary 1.2

**B1. Theorem 1.1, the choice of `ε`** (`thm:main`, proof).  *Paper:* `ε` sufficiently small.
*Lean:* `ε = min 1 (δ / (2 (1 + 2 C_β)))`, `A = ε/480`, `B = 2 ε C_β`, ellipticity constants
`1 − ε/480` and `1 + ε/480`.  *Effect:* choice.

**B2. Theorem 1.1, the time derivative** (`thm:main`, `u ∈ C¹([0,1];V')`).  *Lean:* `u` is
continuous into `V` and `t ↦ u(t) ∈ V'` is differentiable, with continuous derivative, on all of
`ℝ` (`continuous_uV`, `hasDerivAt_ofH10_uV`, `continuous_uV'`); the statement asserts the
one-sided form on `[0,1]`.  *Effect:* stronger (in the library), the paper's form (in the
statement).

**B3. Theorem 1.1, the equation** (`thm:main`, "in `V'` for every `t ∈ [0,1]`").  *Lean:* the
equation holds in `V'` for every `t ∈ ℝ` (`equation_uV`), and the elliptic part is represented by
`-∂ₓ(𝔞∂ₓu)(t) ∈ H` for every `t` (`form_uV`).  *Effect:* stronger.

**B4. Theorem 1.1, `u` is the Lions solution** (`thm:main`).  *Lean:* the statement contains both
`IsLionsSolution … u` and uniqueness in that class (A3, A9).  *Effect:* as stated.

**B5. Corollary 1.2, the domain** (`cor:bounded-domains`).  *Paper:* a bounded domain `Ω ⊂ ℝ^d`.
*Lean:* the statement assumes a bounded non-empty open set (connectedness is dropped); the proof
uses neither boundedness nor connectedness: `lions_counterexample_open`
(`LionsC12/Domains/Corollary.lean`) proves the conclusion for every non-empty open `Ω ⊆ ℝ^d`.
*Effect:* stronger.

**B6. Corollary 1.2, the matrix norm** (`cor:bounded-domains`).  *Lean:* `𝔅(t,x) = 𝔟(t,x) Id_d` is
`isoCoeff 𝔟 t x`, a continuous linear map of `EuclideanSpace ℝ (Fin d)`, and
`L^∞(Ω;ℝ^{d×d})` is `eLpNorm · ∞` of the operator norm; "real symmetric" is `IsSelfAdjoint` and
uniform ellipticity is `λ‖ξ‖² ≤ ⟨𝔅ξ, ξ⟩`.  All norms on `ℝ^{d×d}` give the same space; for
`𝔟 Id_d − 𝔟' Id_d` the operator norm is `|𝔟 − 𝔟'|`.  *Effect:* different form.

**B7. Corollary 1.2, the localisation** (proof of `cor:bounded-domains`).  *Paper:*
`χ ∈ C_c^∞(Q')` nonzero and real, `Q' = (−1,1)^{d−1}`, `x₀ + rK ⋐ Ω` with `K = [0,π] × \overline{Q'}`,
and `W = ũ`, `G = f̃` for `d = 1`.  *Lean:* `χ` is the smooth bump `bumpE` of Mathlib, supported in
the closed ball of radius `1/2`; `K` is `boxK`; `exists_scale` (`LionsC12/Domains/Main.lean`) gives
`x₀` and `r`.  `d = 1` is `d = n + 1` with `n = 0`: `ℝ⁰` is a point, `χ ≡ 1` and `Δ'χ = 0`, so that
`W = ũ` and `G = f̃`, on `EuclideanSpace ℝ (Fin 1)` in place of `ℝ`.
`ε = min(1, δr/(2(1 + 2C_β)))`.  *Effect:* choice.

**B8. Corollary 1.2, `U ∈ C¹([0,1];V_Ω')`** (proof of `cor:bounded-domains`).  *Paper:*
`∂ₛW = G + div(𝔅_d∇W) ∈ C(ℝ;H⁻¹(ℝ^d))`, and dilation and restriction are bounded in `H⁻¹`.
*Lean:* the dilation followed by the restriction is applied to `W`, `G` and the flux `𝔅_d∇W`, that is
in `L²` and `H¹` only (`pullL`, `exists_pullV`), and the identity `∂ₜU = F + div(𝔟∇U) ∈ C(ℝ;V_Ω')` is
used on `Ω` (`IsWeakSol.localise`, `IsWeakSol.hasDerivWithinAt`).  *Effect:* different form (the same
identity, before or after the change of variables).

## Part C. Sections 2–7

### Section 2

**C2.1. Lemma 2.1, the constant** (`lem:oscillatory-modes`).  *Paper:* `‖p_K‖_{V'} ≤ C K⁻¹`.
*Lean:* `‖p_K‖_{V'} ≤ 6/K` (`norm_p_Hm1_le`, `LionsC12/Interval/Modes.lean`).  *Effect:* stronger
(explicit constant).

**C2.2. Lemma 2.1, `A_{0,H}p_K`** (`eq:oscillatory-mode-laplacian`).  *Lean:* stated as
`IsRealisation one 0 (pV K) g`: `⟨∂ₓp_K, ∂ₓw⟩_H = ⟨g, w⟩_H` for all `w ∈ V`, the realisation in
`H` of the form operator of the coefficient `1`, which is `-∂ₓ²` on `D(A_{0,H}) = H² ∩ H¹₀`
(`isRealisation_one_iff`, `domain_one_eq_H2`; C3.4).  *Effect:* different form.

### Section 3

**C3.1. Proposition 3.2, explicit constants** (`prop:coefficient`).  *Paper:*
`‖𝔞 − 1‖_{L^∞} ≤ Cε` and `‖𝔞(t) − 𝔞(s)‖_{L^∞} ≤ Cε|t − s|^{1/2}`.  *Lean:* pointwise at every
`(t,x)`: `|𝔞 − 1| ≤ ε/480` (`abs_a_sub_one_le`) and `|𝔞(t,x) − 𝔞(s,x)| ≤ 2εC_β|t − s|^{1/2}`
(`abs_a_sub_le`, `LionsC12/Coefficient/Holder.lean`), with `C_β` depending only on the cutoff;
the `L^∞` forms are `eLpNorm_a_sub_one_le`, `eLpNorm_a_sub_le`.  *Effect:* stronger.

**C3.2. Proposition 3.3, explicit constants** (`prop:holder-sharp`).  *Paper:* for `j` sufficiently
large there is an increment `‖𝔞(t_j + h_j) − 𝔞(t_j)‖_{L^∞} ≥ (ε/2)K_{j,1}^{-1}`, found with the
Fourier coefficient `Λ_K`.  *Lean:* the same argument for every `j ≥ 1` (`exists_increment_ge`), with
the lower bound `2^{α−1}π^{−α}εK_{j,1}^{2α−1}` of the Hölder quotient (`exists_holder_quotient_ge`,
`LionsC12/Coefficient/Sharpness.lean`).  *Effect:* stronger (explicit).

**C3.3. Remark 3.1** (*Choice of the frequencies*).  Not formalised (Part D).

**C3.4. Proposition 3.4, the domains** (`prop:frozen-domains`).  *Paper:*
`D(A_H(t)) = D₀ = H²(0,π) ∩ H¹₀(0,π)` and `sup_t ‖A_H(t)‖_{L(D₀,H)} = ∞`.  *Lean:* `D(A_H(t))` and
`D₀ = D(A_{0,H})` are the domains of the realisations in `H` of the forms of `𝔞(t)` and of `1`
(`IsRealisation`, `LionsC12/Interval/FrozenDomain.lean`), and `domain_eq` proves their equality
for every `t`.  `domain_one_eq_H2` identifies `D(A_{0,H})` with `H²(0,π) ∩ H¹₀(0,π)`, the
definition of `D₀` in the paper, where `v ∈ H²` means that `v` and its weak derivative have weak
derivatives in `L²` (`MemH2`, `LionsC12/Interval/DomainH2.lean`), and `domain_eq_H2` states
`D(A_H(t)) = H²(0,π) ∩ H¹₀(0,π)` for every `t`.  `‖A_H(t)‖_{L(D₀,H)} < ∞` for each `t` is `exists_bound_on_D₀` and the
unboundedness is `not_uniform_bound_on_D₀`, with the graph norm `‖v‖_V + ‖A_{0,H}v‖_H`, equivalent
to the paper's `‖v‖_H + ‖A_{0,H}v‖_H` on `D₀`.  *Effect:* different form.

### Section 4

**C4.1. Lemma 4.1** (`lem:solution-regularity`).  *Lean:* the clauses are those of Theorem 1.1
(B2, A2, A4), with the paper's argument: `∑_j v_j` converges uniformly in `V` and `∑_j ∂ₜv_j`
uniformly in `V'`, and the series is differentiated term by term.  "Uniform convergence" is the
summability of the suprema of the blocks (`LionsC12/Interval/Series.lean`), and Mathlib's
theorem on the derivative of a series takes the place of the citation of Amann–Escher.
`∫₀¹ ‖∂ₜu‖²_H = ∞` is `not_integrableOn_utNormSq` for the explicit functions and
`not_exists_L2_rep_uV'` in the paper's spaces.  *Effect:* as stated.

### Section 5

**C5.1. Proposition 5.1** (`prop:forcing`).  *Lean:* `f ∈ C(ℝ;H)` by the uniform convergence of the
two series `∑_j R_j` and `∑_j εL_{β_j}v_j` in `H`, as in the paper (`continuous_fH`,
`LionsC12/Interval/Forcing.lean`); the equation holds for every `t ∈ ℝ` (B3).  *Effect:* stronger
(`ℝ` in place of `[0,1]`).

**C5.2. The remark on the growth of the maximal-regularity constant** (Remark 5.2).  *Paper:*
"these functions are finite sums of smooth functions; hence the problem associated with `𝒜_N` has
maximal `L²`-regularity", and the best constant satisfies `C_N ≥ cε√log(N+1)`.  The first claim is
the classical theorem of Lions for symmetric `C¹` families, which the paper cites in its
introduction and does not prove.  *Lean:* `maxRegConstant_growth`
(`LionsC12/Interval/Truncation.lean`) has the bounds on `𝔞_N` uniform in `N`, `u_N` as a Lions
solution with `∂ₜu_N, A_{N,H}u_N ∈ C([0,1];H)`, `‖f_N‖²_{L²(0,1;H)} ≤ πC_f²` and
`‖∂ₜu_N‖²_{L²(0,1;H)} ≥ (πε²/3072)log(N+1)`.  `truncation_optimalMaxRegConstant`
(`LionsC12/Interval/MaxReg.lean`) shows that the best constant `C_N` is finite and attained and that
`C_N ≥ cε√log(N+1)`, with `c > 0` depending only on the cutoffs.  The cited theorem is proved for these
problems (`truncation_maximal_regularity`): for every `g ∈ L²(0,1;H)` there is a Lions solution whose
derivative and elliptic part lie in `L²(0,1;H)` with `‖w'‖ + ‖A_{N,H}w‖ ≤ C‖g‖`.  The proof is not that
of the reference for `C¹` families: it applies Lions' existence theorem in the triple
`D₀ ⊂ V ⊂ D₀'` with pivot `V`, `D₀ = D(A_{0,H})`, under a Gårding inequality
(`lions_existence_garding`), and uses that `𝔞_N(t,·)` is `C¹` with
`|∂ₓ𝔞_N| ≤ ε Σ_{j≤N} j` uniformly in `t`.  Its constant grows like `exp(cN⁴)`; the paper claims no
upper bound.  *Effect:* as stated, with explicit constants; the paper gives no argument for the
cited theorem, so there is no route to compare.

### Section 6

**C6.1. Lemma 6.1** (`lem:zero-extension-flux`).  *Paper:* `q ∈ L¹(0,1;H¹(0,π))` with vanishing
traces; the identity in `𝒟'((0,1) × ℝ)`.  *Lean:* `zero_extension_flux`
(`LionsC12/Transfer/FluxExtension.lean`) for complex-valued `q ∈ L¹(0,1;W^{1,1}(0,π))`
⊇ `L¹(0,1;H¹(0,π))`, given by the representative that is absolutely continuous in `x`, with `∂ₓq`
integrable on `(0,1) × (0,π)`; the identity holds for every `ψ` that is `C¹` in `x`, which contains the
test functions.  `zero_extension_slice` is the statement at a fixed time.  *Effect:* stronger.

**C6.2. Proposition 6.2** (`prop:line`).  *Lean:* `line_counterexample`
(`LionsC12/Transfer/Line.lean`), on `ℝ` in the spaces `H10 univ`, `L2 univ`, `Hm1 univ`, where
`H¹(ℝ) = H¹₀(ℝ)` is the closure of `C¹_c(ℝ)`.  The paper argues with distributions on `(0,1) × ℝ`;
since `u` is a solution for *every* `t`, Lean applies the fixed-time form of Lemma 6.1
(`zero_extension_slice`) to `q(t) = 𝔞(t)∂ₓu(t)` for every `t` (`weak_line`).  `∂ₜũ ∉ L²` says that no
function in `L²(0,1;L²(ℝ))` is the distributional derivative of `ũ`, even with values in `H⁻¹(ℝ)`.
Uniqueness and `f̃ ∈ L²(0,1;L²(ℝ))` are part of the statement.  *Effect:* different form.

**C6.3. Proposition 6.3** (`prop:tensor`).  *Paper:* "tensoring with `χ` defines bounded maps on the
relevant Sobolev and Bochner spaces, and a straightforward calculation gives" the equation.
*Lean:* `fullspace_counterexample` (`LionsC12/Domains/FullSpace.lean`), with these details: the bounded
maps are `tensL` on `L²` and `tensV` on `H¹`, the calculation is `tens_weak`
(`LionsC12/Domains/Tensor.lean`), again at every fixed `t`, and the failure is proved with the
operator `P_χ` of the paper (`projL`, `not_memLp_utT`).  `fullspace_counterexample_of` is the statement
for an arbitrary nonzero real `χ ∈ C_c^∞(ℝ^{d−1})`.  The step from the divergence-form equation to a
Lions solution, which is the same on `ℝ^d` and on `Ω`, is `IsWeakSol`
(`LionsC12/Domains/WeakSolution.lean`).  *Effect:* as stated, with the details the paper leaves to
the reader.

### Section 7

**C7.1. Corollary 7.1, the cited theorems** (`sec:endpoint-exclusions`).  *Paper:* each of (i)–(iv)
is excluded by contradiction: the hypothesis is sufficient for maximal `L²`-regularity by a theorem
of Dier, Haak–Ouhabaz, Achache–Ouhabaz or Auscher–Egert, and maximal regularity fails by
Theorem 1.1.  *Lean:* `endpoint_exclusions_of_cited_theorems` (`LionsC12/Endpoint/Exclusion.lean`)
carries out this argument.  The four theorems are not proved; they are the explicit hypotheses
`DierTheorem`, `HaakOuhabazTheorem`, `AchacheOuhabazTheorem`, `AuscherEgertTheorem`
(`LionsC12/Endpoint/Literature.lean`), and no axiom is added.  Everything else in the paper's proof is
proved: the reductions from the coefficient to the forms (with `G(t) = Var_X(𝔞;[0,t])` in (i)), the
two side conditions of Achache–Ouhabaz (C7.7), and the failure of maximal regularity
(`not_hasMaxReg`).  *Effect:* conditional on the four cited theorems, as in the paper; see C7.8 for the
version without this condition.

**C7.2. The operator norm** (§7, `‖𝒜(t) − 𝒜(s)‖_{L(V,V')} ≤ ‖𝔞(t) − 𝔞(s)‖_X`).  *Lean:* for the operators
`AOp D ε t : V → V'` the inequality is `norm_AOp_sub_le`, with the graph norm of `V` on both sides of
the pairing (A1).  In addition the norm, written as the supremum `formOpDist`, is proved *equal* to
`‖𝔞(t) − 𝔞(s)‖_{L^∞(0,π)}` (`formOpDist_eq_eLpNorm`, `formOpDist_a`, `LionsC12/Endpoint/OpNorm.lean`).
`X = L^∞(0,π)` is `Lp ℝ ∞ (volume.restrict (Ioo 0 π))` and the coefficient path is `aX`.
*Effect:* stronger.  A hypothesis with `‖∂ₓv‖_H` in place of the graph norm, as in the paper, is
the stronger hypothesis, so its failure is contained in the Lean statement.

**C7.3. (i) bounded variation.**  *Lean:* `¬ HasFormBV (AOp D ε)`, no `g` monotone on `[0,1]`
satisfies Dier's estimate for `0 ≤ s ≤ t ≤ 1`, and `¬ BoundedVariationOn (aX D ε) (Icc 0 1)`.
*Effect:* as stated.

**C7.4. (ii) Dini modulus.**  *Lean:* `IsDiniModulus`: `ω : ℝ → ℝ` monotone and non-negative on `[0,1]`,
and "`∫₀¹ ω(r) r^{−3/2} dr < ∞`" is finiteness of the lower Lebesgue integral of `ofReal (ω r / r^{3/2})`
on `(0,1)`; `HasDiniModulus` adds the estimate for `s, t ∈ [0,1]`.  *Effect:* as stated.

**C7.5. (iii) piecewise `H^{1/2}`.**  *Lean:* a partition is `u : Fin (N+1) → ℝ`, strictly
monotone, `u 0 = 0`, `u N = 1` (`IsPartition`); `H^{1/2}` on a piece is membership in `L²` and
finiteness of the Gagliardo seminorm `∫⁻∫⁻ ‖g(t) − g(s)‖² / (t − s)²` (`IsHhalf`), for
`g = 𝒜 : [0,1] → L(V,V')` and `g = 𝔞 : [0,1] → X`.  *Effect:* as stated.

**C7.6. (iv) the Auscher–Egert condition.**  *Lean:* `AuscherEgertCondition`: intervals are `(p,q)`
with `0 ≤ p < q ≤ 1`; `M` is an element of `ℝ≥0∞` below `⊤`; integrals are lower Lebesgue integrals;
the supremum is inside the almost-everywhere quantifier, as in the paper.
`not_exists_auscherEgert_bound'` excludes even the weaker hypothesis in which the null set may depend
on the interval.  *Effect:* stronger.

**C7.7. The cited theorems in Lean, and the side conditions of Achache–Ouhabaz** (proof of
Corollary 7.1).  *Lean:* the four theorems are stated in the special case that is needed: time
interval `[0,1]`, exponent `2`, zero initial value, separable complex Hilbert spaces, symmetric
coercive forms with measurable `t ↦ 𝔞(t)[v,w]`, and, for Auscher–Egert, real scalar coefficients on
an open subset of `ℝ` with Dirichlet conditions.  As a hypothesis, a special case is weaker than the
published theorem.  Local smallness (`isLocallySmall_AOp`) has the constant `4C_β²ε²`
(`iSup_lintegral_formOpDist_sq_div_le`).  The uniform Kato property (`uniformKato_AOp`) is proved for the
square root itself: `A_H(t)` is a positive self-adjoint operator (`isSelfAdjoint_AH`), and its
positive self-adjoint square root `S` has `D(S) = V` and `‖S v‖² = 𝔞(t)[v,v]`
(`IsSymmCoercive.exists_isPosSqrt_realisation`, `LionsC12/Lions/Kato.lean`).  Where the paper
invokes the spectral theorem for `A_H(t)`, Lean uses the continuous functional calculus of the bounded
operator `A_H(t)^{-1}`, since Mathlib has no spectral theorem for unbounded operators.  That `S` is
the *only* positive square root is not proved; the theorems do not need it.
Achache and Ouhabaz state piecewise `H^{1/2}` regularity and (2.1) as two conditions, each with its own
partition, and so does Lean; the paper's common refinement of the two partitions is therefore not
needed.  *Effect:* different form.

**C7.8. Corollary 7.1 without the cited theorems** (addition).  `endpoint_exclusions`
(`LionsC12/Endpoint/Main.lean`) has the same conclusion as `endpoint_exclusions_of_cited_theorems`,
word for word, and no hypothesis.  It is proved from the construction (`BV`, `Dini`, `Gagliardo` in
`LionsC12/Endpoint/`): by the lower bound of Proposition 3.3 for the increments, the variation on each
`J_j` is at least `ε`, the Dini integral dominates a harmonic series, and the Gagliardo energy of block
`j` is at least `cε²/(j+1)`; in (iv), `|I|⁻¹∫∫_{I×I}` over `I = J_j`, integrated in `x`, grows like
`M_j = j`.  `endpoint_hypotheses_fail` writes out all definitions.  *Effect:* stronger; the
paper's argument is C7.1.

## Part D. Not formalised

**D1. Remark 3.1** (*Choice of the frequencies*): a comment that the factor 16 could be replaced
by a dyadic family; no claim of the paper depends on it.

**D2. The sufficiency theorems cited in Section 7**: Dier [Theorem 4.1], Haak–Ouhabaz
[Theorem 1.2], Achache–Ouhabaz [Theorem 2.2] and Auscher–Egert [Theorem 2, condition (8)] are stated
and not proved.  They enter `endpoint_exclusions_of_cited_theorems` as hypotheses and nothing else
(C7.1, C7.8).

## Part E. Material not in the paper

**E1. Lions' theorem on real Gelfand triples** (`LionsC12/Lions/`): Lions' projection theorem,
existence (`lions_existence`), the Lions–Magenes energy identity (`lions_magenes`), uniqueness
(`lions_uniqueness`), and the representative in `C([0,T);H)` (`variational_continuous`; continuity up
to `T` is not proved, and is not used).  The paper cites Lions' theorem.

**E2. Corollary 1.2 on every non-empty open set** (`lions_counterexample_open`); see B5.

**E3. The explicit layer** (`LionsC12/Construction/`, `Modes/`, `Coefficient/`, `Solution/`,
`Forcing/`).  The objects of Sections 2–5 are first given as explicit real functions of `(t,x)` with
classical derivatives (`HasDerivAt`); the pointwise estimates, the algebraic identities and the
integrals over `(0,π)` of the paper are proved for these functions, with `finsum`s over the
blocks.  The statements in the paper's spaces (`LionsC12/Interval/`, `Transfer/`, `Domains/`,
`Endpoint/`) turn the functions into elements of `L²`, `H¹₀` and `H⁻¹`.

**E4. Section 7 without the literature**: Corollary 7.1 is also proved unconditionally (C7.8), and the
operator norm of a form increment is computed exactly (C7.2).

**E5. Material on symmetric forms** (`LionsC12/Lions/Kato.lean`): the self-adjoint realisation of a
bounded symmetric coercive form and its square root (C7.7), which the paper uses as known.
