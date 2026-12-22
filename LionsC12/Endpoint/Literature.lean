module

public import LionsC12.Lions.Kato
public import LionsC12.Spaces.Forms
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The sufficient conditions for maximal regularity cited in Section 7

Section 7 of the paper compares the construction with four theorems of the literature, each of
which gives maximal `L²`-regularity in `H` under a regularity hypothesis on the forms at the
endpoint `1/2`.  This file **states** them; they are not proved here.  Each is a `Prop`
(`DierTheorem`, `HaakOuhabazTheorem`, `AchacheOuhabazTheorem`, `AuscherEgertTheorem`) and enters
`LionsC12.Endpoint.Exclusion` as an explicit hypothesis.  No axiom is added.

The setting is that of the paper: a complex Gelfand triple `j : V ↪ H` of separable Hilbert
spaces, operators `𝒜(t) : V → V'` (`V'` the anti-dual) for `t ∈ [0,1]`, and Lions solutions with
zero initial value (`IsLionsSol`).

* `HasMaxReg j a` — maximal `L²`-regularity in `H`;
* `IsSymmFormPath` — the standing hypotheses, for symmetric coercive forms;
* `HasFormBV`, `HasDiniModulus`, `IsPiecewiseHhalf`, `IsLocallySmall`, `UniformKato`,
  `AuscherEgertCondition` — the hypotheses of the four theorems.

The theorems are stated in the special case needed here (time interval `[0,1]`, zero initial
value, symmetric coercive forms; real scalar coefficients in one dimension for Auscher–Egert).
As they are hypotheses, a special case is a weaker assumption than the published theorem.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Maximal regularity and the standing hypotheses -/

/-- **Maximal `L²`-regularity in `H`** on `(0,1)` with zero initial value: for every
`f ∈ L²(0,1;H)` there is a Lions variational solution `w` of `w' + 𝒜(t)w = f`, `w(0) = 0`, with
`∂ₜw ∈ L²(0,1;H)`. -/
def HasMaxReg (j : V →L[ℂ] H) (a : ℝ → V → V → ℂ) : Prop :=
  ∀ f : ℝ → H, MemLp f 2 μ01 → ∃ w : ℝ → V, IsLionsSol j a f w ∧
    ∃ G : ℝ → H, MemLp G 2 μ01 ∧ HasWeakDeriv (fun t => ofHL j (j (w t))) (fun t => ofHL j (G t))

/-- The standing hypotheses for `t ∈ [0,1]`: `t ↦ 𝔞(t)[v,w]` is measurable, and the forms are
uniformly bounded by `M`, symmetric and uniformly coercive with constant `α > 0`. -/
structure IsSymmFormPath (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) (M α : ℝ) : Prop where
  measurable : ∀ v w, AEStronglyMeasurable (fun t => 𝒜 t v w) μ01
  bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖𝒜 t‖ ≤ M
  coercive : ∀ t ∈ Icc (0 : ℝ) 1, IsSymmCoercive (𝒜 t) α

/-! ### The regularity hypotheses -/

/-- **Bounded variation of the forms** in the sense of Dier: there is a nondecreasing
`g : [0,1] → ℝ` with `|𝔞(t)[v,w] − 𝔞(s)[v,w]| ≤ (g(t) − g(s)) ‖v‖_V ‖w‖_V` for `s ≤ t`. -/
def HasFormBV (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ v w : V,
    ‖𝒜 t v w - 𝒜 s v w‖ ≤ (g t - g s) * ‖v‖ * ‖w‖

/-- `ω : [0,1] → [0,∞)` is nondecreasing with `∫₀¹ ω(r) r^{-3/2} dr < ∞`. -/
structure IsDiniModulus (ω : ℝ → ℝ) : Prop where
  monotoneOn : MonotoneOn ω (Icc 0 1)
  nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ ω r
  integral_lt_top : ∫⁻ r in Ioo 0 1, ENNReal.ofReal (ω r / r ^ ((3 : ℝ) / 2)) < ⊤

/-- **The Dini hypothesis** of Haak and Ouhabaz:
`|𝔞(t)[v,w] − 𝔞(s)[v,w]| ≤ ω(|t − s|) ‖v‖_V ‖w‖_V` with `ω` as in `IsDiniModulus`. -/
def HasDiniModulus (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  ∃ ω : ℝ → ℝ, IsDiniModulus ω ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v w : V,
    ‖𝒜 t v w - 𝒜 s v w‖ ≤ ω |t - s| * ‖v‖ * ‖w‖

/-- A partition `0 = t₀ < t₁ < … < t_N = 1`. -/
structure IsPartition {N : ℕ} (u : Fin (N + 1) → ℝ) : Prop where
  strictMono : StrictMono u
  zero : u 0 = 0
  last : u (Fin.last N) = 1

/-- `g ∈ H^{1/2}((p,q);X)`: `g ∈ L²((p,q);X)` and
`∫∫_{(p,q)²} ‖g(t) − g(s)‖²_X / |t − s|² ds dt < ∞`. -/
structure IsHhalf {X : Type*} [NormedAddCommGroup X] (g : ℝ → X) (p q : ℝ) : Prop where
  memLp : MemLp g 2 (volume.restrict (Ioo p q))
  seminorm_lt_top :
    ∫⁻ t in Ioo p q, ∫⁻ s in Ioo p q, ‖g t - g s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) < ⊤

/-- `g : [0,1] → X` is **piecewise `H^{1/2}`**: it belongs to `H^{1/2}` on every piece of some
finite partition of `[0,1]`. -/
def IsPiecewiseHhalf {X : Type*} [NormedAddCommGroup X] (g : ℝ → X) : Prop :=
  ∃ (N : ℕ) (u : Fin (N + 1) → ℝ), IsPartition u ∧
    ∀ k : Fin N, IsHhalf g (u k.castSucc) (u k.succ)

/-- **Local smallness**, condition (2.1) of Achache and Ouhabaz: for every `δ > 0` there is a
partition of `[0,1]` with `sup_{t ∈ I} ∫_I ‖𝒜(t) − 𝒜(s)‖²_{L(V,V')} / |t − s| ds < δ` on each of
its pieces `I`. -/
def IsLocallySmall (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (u : Fin (N + 1) → ℝ), IsPartition u ∧ ∀ k : Fin N,
    ⨆ t ∈ Ioo (u k.castSucc) (u k.succ), ∫⁻ s in Ioo (u k.castSucc) (u k.succ),
      ‖𝒜 t - 𝒜 s‖ₑ ^ 2 / ENNReal.ofReal |t - s| < ENNReal.ofReal δ

/-- **The uniform Kato square-root property** for symmetric forms: the positive self-adjoint
square roots of the realisations satisfy `D(A_H(t)^{1/2}) = V` and
`c ‖v‖_V ≤ ‖A_H(t)^{1/2} v‖_H ≤ C ‖v‖_V`, with `c, C > 0` independent of `t ∈ [0,1]`. -/
def UniformKato [CompleteSpace H] (j : V →L[ℂ] H) (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ S : H →ₗ.[ℂ] H,
    IsPosSqrt S (realisation j (𝒜 t)) ∧ (S.domain : Set H) = range j ∧
    ∀ (v : V) (hv : j v ∈ S.domain), c * ‖v‖ ≤ ‖S ⟨j v, hv⟩‖ ∧ ‖S ⟨j v, hv⟩‖ ≤ C * ‖v‖

/-- **The scale-invariant square condition** (8) of Auscher and Egert for a real coefficient on
`U`: there is `M < ∞` such that, for a.e. `x ∈ U`,
`sup_{I ⊆ [0,1]} |I|⁻¹ ∫∫_{I×I} |𝔟(t,x) − 𝔟(s,x)|² / |t − s|² ds dt ≤ M`. -/
def AuscherEgertCondition (U : Set ℝ) (𝔟 : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ᵐ x ∂(volume.restrict U),
    (⨆ (p : ℝ) (q : ℝ) (_ : 0 ≤ p) (_ : p < q) (_ : q ≤ 1),
      (ENNReal.ofReal (q - p))⁻¹ * ∫⁻ t in Ioo p q, ∫⁻ s in Ioo p q,
        ENNReal.ofReal ((𝔟 t x - 𝔟 s x) ^ 2 / (t - s) ^ 2)) ≤ M

/-! ### The cited theorems -/

/-- **Dier**, *Non-autonomous maximal regularity for forms of bounded variation*,
J. Math. Anal. Appl. 425 (2015), Theorem 4.1, for zero initial value: symmetric coercive forms of
bounded variation have maximal `L²`-regularity in `H`.  Stated, not proved. -/
def DierTheorem : Prop :=
  ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (j : V →L[ℂ] H)
    (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) (M α : ℝ), Function.Injective j → DenseRange j →
    IsSymmFormPath 𝒜 M α → HasFormBV 𝒜 → HasMaxReg j fun t v w => 𝒜 t v w

/-- **Haak and Ouhabaz**, *Maximal regularity for non-autonomous evolution equations*,
Math. Ann. 363 (2015), Theorem 1.2, for `p = 2`, zero initial value and symmetric coercive
forms: the Dini hypothesis gives maximal `L²`-regularity in `H`.  Stated, not proved. -/
def HaakOuhabazTheorem : Prop :=
  ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (j : V →L[ℂ] H)
    (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) (M α : ℝ), Function.Injective j → DenseRange j →
    IsSymmFormPath 𝒜 M α → HasDiniModulus 𝒜 → HasMaxReg j fun t v w => 𝒜 t v w

/-- **Achache and Ouhabaz**, *Lions' maximal regularity problem with `H^{1/2}`-regularity in
time*, J. Differential Equations 266 (2019), Theorem 2.2, for zero initial value and symmetric
coercive forms: if the uniform Kato square-root property and the local smallness condition (2.1)
hold and `𝒜 : [0,1] → L(V,V')` is piecewise `H^{1/2}`, there is maximal `L²`-regularity in `H`.
Stated, not proved. -/
def AchacheOuhabazTheorem : Prop :=
  ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (j : V →L[ℂ] H)
    (𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ) (M α : ℝ), Function.Injective j → DenseRange j →
    IsSymmFormPath 𝒜 M α → UniformKato j 𝒜 → IsLocallySmall 𝒜 → IsPiecewiseHhalf 𝒜 →
    HasMaxReg j fun t v w => 𝒜 t v w

/-- **Auscher and Egert**, *On non-autonomous maximal regularity for elliptic operators in
divergence form*, Arch. Math. 107 (2016), Theorem 2, for real scalar coefficients on a nonempty
open set `U ⊆ ℝ` with Dirichlet boundary conditions: for a bounded, measurable, uniformly
elliptic coefficient, condition (8) gives maximal `L²`-regularity in `L²(U)`.  Stated, not
proved. -/
def AuscherEgertTheorem : Prop :=
  ∀ (U : Set ℝ) (𝔟 : ℝ → ℝ → ℝ) (lam Λ : ℝ), IsOpen U → U.Nonempty → 0 < lam →
    Measurable (fun q : ℝ × ℝ => 𝔟 q.1 q.2) → (∀ t x, lam ≤ 𝔟 t x ∧ 𝔟 t x ≤ Λ) →
    AuscherEgertCondition U 𝔟 → HasMaxReg (val U) (form U 𝔟)

/-! ### The uniform Kato property for symmetric coercive forms -/

/-- Uniformly bounded, symmetric, uniformly coercive forms have the **uniform Kato square-root
property**, because `‖A_H(t)^{1/2} v‖² = 𝔞(t)[v,v]` lies between `α ‖v‖²` and `M ‖v‖²`. -/
theorem IsSymmFormPath.uniformKato [CompleteSpace V] [CompleteSpace H] {j : V →L[ℂ] H}
    (hj : Function.Injective j) (hd : DenseRange j) {𝒜 : ℝ → V →L[ℂ] V →L⋆[ℂ] ℂ} {M α : ℝ}
    (h : IsSymmFormPath 𝒜 M α) : UniformKato j 𝒜 := by
  have hα : 0 < α := (h.coercive 0 ⟨le_rfl, zero_le_one⟩).pos
  have hM : 0 ≤ M := (norm_nonneg (𝒜 0)).trans (h.bound 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨Real.sqrt α, Real.sqrt M + 1, Real.sqrt_pos.2 hα, by positivity, fun t ht => ?_⟩
  obtain ⟨S, hS, hdom, hnorm⟩ := (h.coercive t ht).exists_isPosSqrt_realisation hj hd
  refine ⟨S, hS, hdom, fun v hv => ⟨?_, ?_⟩⟩
  · refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [mul_pow, Real.sq_sqrt hα.le, hnorm]
    exact (h.coercive t ht).coercive v
  · have h1 : ‖S ⟨j v, hv⟩‖ ≤ Real.sqrt M * ‖v‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hM, hnorm]
      exact (re_self_le_opNorm (𝒜 t) v).trans (by gcongr; exact h.bound t ht)
    refine h1.trans ?_
    gcongr
    linarith

end LionsC12
