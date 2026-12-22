module

public import LionsC12.Spaces.Line
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Bounded operators between `L²` spaces and between closures of graphs

Section 6 of the paper transports the interval solution to `ℝ`, to `ℝ^d` and to a domain `Ω` by
bounded linear maps: the zero extension `E₀`, tensoring with a fixed function `χ`, the parabolic
dilation, restriction and multiplication by a cut-off function.  Each of them is given on functions
by an explicit formula `A`.

* `IsL2Op μ ν A C` — `A` is linear, respects equality almost everywhere, and
  `∫ ‖A f‖² dν ≤ C ∫ ‖f‖² dμ`; `IsL2Op.toCLM` is the operator `L²(μ) → L²(ν)`, represented by
  `A` (`IsL2Op.coe_toCLM`);
* `graphMap a b c` — the operator `(v, g) ↦ (a v, b v + c g)`, the form in which a bounded map
  acts on the pairs `(v, ∇v)`;
* `closureMap` — a bounded operator which maps a set `S` into a set `S'` maps the closed linear
  span of `S` into that of `S'`.  With the graphs of the test functions for `S` and `S'` this is
  the boundedness of the operator between the spaces `H¹₀`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- `‖h‖²_{L²} = ∫ ‖h‖²`. -/
theorem norm_toLp_sq {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
    {h : X → F} (hm : MemLp h 2 μ) :
    ‖hm.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂μ := by
  have e := (Lp.memLp (hm.toLp h)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top
  rw [Lp.norm_def, e, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]

section Op

variable {α β F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {μ : Measure α} {ν : Measure β}

/-- A linear operator `A` on functions which is bounded from `L²(μ)` to `L²(ν)`. -/
structure IsL2Op (μ : Measure α) (ν : Measure β) (A : (α → F) → β → G) (C : ℝ) : Prop where
  add : ∀ f g, A (f + g) = A f + A g
  smul : ∀ (c : ℂ) f, A (c • f) = c • A f
  congr : ∀ {f g}, f =ᵐ[μ] g → A f =ᵐ[ν] A g
  memLp : ∀ {f}, MemLp f 2 μ → MemLp (A f) 2 ν
  bound : ∀ {f}, MemLp f 2 μ → ∫ y, ‖A f y‖ ^ 2 ∂ν ≤ C * ∫ x, ‖f x‖ ^ 2 ∂μ

namespace IsL2Op

variable {A : (α → F) → β → G} {C : ℝ} (h : IsL2Op μ ν A C)

/-- The bounded operator `L²(μ) → L²(ν)` defined by `A`. -/
def toCLM : Lp F 2 μ →L[ℂ] Lp G 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (h.memLp (Lp.memLp f)).toLp (A f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ← h.add]
        exact h.congr (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff, ← h.smul]
        exact h.congr (Lp.coeFn_smul c f) }
    (Real.sqrt |C|) fun f => by
      rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul (abs_nonneg C)]
      refine Real.le_sqrt_of_sq_le ?_
      have hf : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
        conv_lhs => rw [← Lp.toLp_coeFn f (Lp.memLp f)]
        exact norm_toLp_sq (Lp.memLp f)
      change ‖(h.memLp (Lp.memLp f)).toLp (A f)‖ ^ 2 ≤ _
      rw [norm_toLp_sq, hf]
      exact (h.bound (Lp.memLp f)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun x => sq_nonneg _))

/-- The operator is represented by `A`. -/
theorem coe_toCLM (f : Lp F 2 μ) : ⇑(h.toCLM f) =ᵐ[ν] A f :=
  (h.memLp (Lp.memLp f)).coeFn_toLp

/-- The operator is represented by `A` applied to any representative. -/
theorem coe_toCLM_of_ae {f : Lp F 2 μ} {g : α → F} (e : f =ᵐ[μ] g) : ⇑(h.toCLM f) =ᵐ[ν] A g :=
  (h.coe_toCLM f).trans (h.congr e)

end IsL2Op

end Op

/-! ### Graphs -/

section Graph

variable {X Y X' Y' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
  [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']

/-- The operator `(v, g) ↦ (a v, b v + c g)`. -/
def graphMap (a : X →L[ℂ] X') (b : X →L[ℂ] Y') (c : Y →L[ℂ] Y') :
    WithLp 2 (X × Y) →L[ℂ] WithLp 2 (X' × Y') :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ X' Y').symm :
    X' × Y' →L[ℂ] WithLp 2 (X' × Y')).comp
      ((a.comp (WithLp.fstL 2 ℂ X Y)).prod
        (b.comp (WithLp.fstL 2 ℂ X Y) + c.comp (WithLp.sndL 2 ℂ X Y)))

theorem graphMap_apply (a : X →L[ℂ] X') (b : X →L[ℂ] Y') (c : Y →L[ℂ] Y')
    (p : WithLp 2 (X × Y)) :
    graphMap a b c p = WithLp.toLp 2 (a (WithLp.ofLp p).1, b (WithLp.ofLp p).1
      + c (WithLp.ofLp p).2) := rfl

/-- A bounded operator which maps `S` into the closed span of `S'` maps the closed span of `S`
into that of `S'`. -/
theorem map_mem_closure_span {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {S : Set E} {S' : Set E'} (Φ : E →L[ℂ] E')
    (h : ∀ p ∈ S, Φ p ∈ S') {p : E} (hp : p ∈ (Submodule.span ℂ S).topologicalClosure) :
    Φ p ∈ (Submodule.span ℂ S').topologicalClosure := by
  have hle : (Submodule.span ℂ S).topologicalClosure
      ≤ ((Submodule.span ℂ S').topologicalClosure).comap (Φ : E →ₗ[ℂ] E') := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) ?_
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (h q hq))
    · exact (Submodule.isClosed_topologicalClosure _).preimage Φ.continuous
  exact hle hp

/-- The restriction of a bounded operator to the closed spans. -/
def closureMap {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (S : Set E) (S' : Set E') (Φ : E →L[ℂ] E')
    (h : ∀ p ∈ S, Φ p ∈ S') :
    (Submodule.span ℂ S).topologicalClosure →L[ℂ] (Submodule.span ℂ S').topologicalClosure :=
  (Φ.comp (Submodule.span ℂ S).topologicalClosure.subtypeL).codRestrict _ fun p =>
    map_mem_closure_span Φ h p.2

end Graph

end LionsC12
