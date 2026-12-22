module

public import LionsC12.Domains.Coordinates
public import LionsC12.Spaces.L2Op

/-!
# Tensoring with `χ ∈ C_c^∞(ℝ^{d-1})`

The maps used in the proof of Proposition 6.3 of the paper.  Write `x = (x₁,x') ∈ ℝ × ℝ^n`, let
`χ ∈ C_c^∞(ℝ^n)` be real-valued (`IsBumpFn`) and let `Δ'` be the Laplacian in `x'` (`lapQ`).

* `tensL X : L²(ℝ) → L²(ℝ^{n+1};G)`, `h ↦ h ⊗ X`, for a square integrable `X : ℝ^n → G`; its
  norm is that of `X` (`isL2Op_tens`);
* `tensV χ : H¹(ℝ) → H¹(ℝ^{n+1})`, `v ↦ v ⊗ χ`, with the gradient `(∂ₓv ⊗ χ, v ⊗ ∇'χ)`
  (`valΩ_tensV`, `gradΩ_tensV`);
* `tens_weak` — if `-∂ₓq = k` on `ℝ`, then
  `-div(q ⊗ χ, g ⊗ ∇'χ) = k ⊗ χ - g ⊗ Δ'χ` on `ℝ^{n+1}`;
* `projL χ : L²(ℝ^{n+1}) → L²(ℝ)`, the operator
  `P_χΨ(x₁) = ‖χ‖⁻² ∫ Ψ(x₁,x')χ(x') dx'` (`coe_projL`), with `P_χ(h ⊗ χ) = h` (`projL_tensL`).
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {n : ℕ}

/-! ### Derivatives of `Q` -/

/-- `∂ⱼQ`. -/
def dQ (Q : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ Q y (EuclideanSpace.single j 1)

/-- `∂ⱼ∂ⱼQ`. -/
def d2Q (Q : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (dQ Q j) y (EuclideanSpace.single j 1)

/-- `ΔQ = Σⱼ ∂ⱼ∂ⱼQ`. -/
def lapQ (Q : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j, d2Q Q j y

/-- A smooth compactly supported function on `ℝ^n`. -/
structure IsBumpFn (Q : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  hasCompactSupport : HasCompactSupport Q

namespace IsBumpFn

variable {Q : EuclideanSpace ℝ (Fin n) → ℝ} (hQ : IsBumpFn Q)
include hQ

theorem continuous : Continuous Q := hQ.contDiff.continuous

theorem differentiable : Differentiable ℝ Q := hQ.contDiff.differentiable (by simp)

theorem contDiff_dQ (j : Fin n) : ContDiff ℝ ∞ (dQ Q j) :=
  (hQ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_dQ (j : Fin n) : Continuous (dQ Q j) := (hQ.contDiff_dQ j).continuous

theorem differentiable_dQ (j : Fin n) : Differentiable ℝ (dQ Q j) :=
  (hQ.contDiff_dQ j).differentiable (by simp)

theorem continuous_d2Q (j : Fin n) : Continuous (d2Q Q j) :=
  ((hQ.contDiff_dQ j).continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_lapQ : Continuous (lapQ Q) :=
  continuous_finsetSum _ fun j _ => hQ.continuous_d2Q j

theorem hasCompactSupport_dQ (j : Fin n) : HasCompactSupport (dQ Q j) :=
  (hQ.hasCompactSupport.fderiv ℝ).mono fun y hy h0 => hy (by simp [dQ, h0])

theorem hasCompactSupport_d2Q (j : Fin n) : HasCompactSupport (d2Q Q j) :=
  ((hQ.hasCompactSupport_dQ j).fderiv ℝ).mono fun y hy h0 => hy (by simp [d2Q, h0])

theorem hasCompactSupport_lapQ : HasCompactSupport (lapQ Q) := by
  refine HasCompactSupport.intro' (K := ⋃ j, tsupport (d2Q Q j))
    (isCompact_iUnion fun j => hQ.hasCompactSupport_d2Q j)
    (isClosed_iUnion_of_finite fun j => isClosed_tsupport _) fun y hy => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hy (mem_iUnion.2 ⟨j, h⟩)

theorem bdd : ∃ C, ∀ y, |Q y| ≤ C :=
  hQ.continuous.bounded_above_of_compact_support hQ.hasCompactSupport

theorem bdd_dQ (j : Fin n) : ∃ C, ∀ y, |dQ Q j y| ≤ C :=
  (hQ.continuous_dQ j).bounded_above_of_compact_support (hQ.hasCompactSupport_dQ j)

theorem bdd_d2Q (j : Fin n) : ∃ C, ∀ y, |d2Q Q j y| ≤ C :=
  (hQ.continuous_d2Q j).bounded_above_of_compact_support (hQ.hasCompactSupport_d2Q j)

theorem bdd_lapQ : ∃ C, ∀ y, |lapQ Q y| ≤ C :=
  hQ.continuous_lapQ.bounded_above_of_compact_support hQ.hasCompactSupport_lapQ

end IsBumpFn

/-! ### The operator `h ↦ h ⊗ X` -/

section TensL

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The function `(h ⊗ X)(x₁,x') = h(x₁) X(x')`. -/
def tensF (X : EuclideanSpace ℝ (Fin n) → G) (h : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin (n + 1))) : G :=
  h (x 0) • X (tailL n x)

theorem quasiMeasurePreserving_head :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) := by
  have h : MeasurePreserving (insE n).toHomeomorph.toMeasurableEquiv (volume.prod volume) volume :=
    measurePreserving_insE n
  exact Measure.quasiMeasurePreserving_fst.comp h.symm.quasiMeasurePreserving

theorem quasiMeasurePreserving_tail :
    QuasiMeasurePreserving (tailL n) := by
  have h : MeasurePreserving (insE n).toHomeomorph.toMeasurableEquiv (volume.prod volume) volume :=
    measurePreserving_insE n
  exact Measure.quasiMeasurePreserving_snd.comp h.symm.quasiMeasurePreserving

theorem integral_tensF_sq (X : EuclideanSpace ℝ (Fin n) → G) (h : ℝ → ℂ) :
    ∫ x, ‖tensF X h x‖ ^ 2 = (∫ y, ‖X y‖ ^ 2) * ∫ s, ‖h s‖ ^ 2 := by
  rw [← integral_comp_insE, mul_comm, ← integral_prod_mul, Measure.volume_eq_prod]
  congr 1
  funext p
  rw [tensF, insE_apply_zero, tailL_insE, norm_smul, mul_pow]

theorem memLp_tensF {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2) {h : ℝ → ℂ}
    (hh : MemLp h 2) : MemLp (tensF X h) 2 := by
  have hm : AEStronglyMeasurable (tensF X h) :=
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_head).smul
      (hX.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_tail)
  rw [memLp_two_iff_integrable_sq_norm hm, ← integrable_comp_insE_iff]
  refine (((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh).mul_prod
    ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX)).congr
    (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, tensF, insE_apply_zero, tailL_insE, norm_smul, mul_pow]

theorem isL2Op_tens {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2) :
    IsL2Op (volume.restrict univ) (volume.restrict univ) (tensF X) (∫ y, ‖X y‖ ^ 2) where
  add f g := by funext x; simp only [tensF, Pi.add_apply, add_smul]
  smul c f := by funext x; simp only [tensF, Pi.smul_apply, smul_assoc]
  congr h := by
    rw [Measure.restrict_univ] at h ⊢
    filter_upwards [quasiMeasurePreserving_head.ae_eq_comp h] with x hx
    simp only [Function.comp_apply] at hx
    rw [tensF, hx, tensF]
  memLp h := by
    rw [Measure.restrict_univ] at h ⊢
    exact memLp_tensF hX h
  bound _ := by
    rw [Measure.restrict_univ, Measure.restrict_univ, integral_tensF_sq]

/-- Tensoring with `X`, `h ↦ h ⊗ X`, from `L²(ℝ)` to `L²(ℝ^{n+1};G)`. -/
def tensL {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2) :
    L2 univ →L[ℂ] Lp G 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (isL2Op_tens hX).toCLM

theorem coe_tensL_of_ae {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2) {h : L2 univ}
    {g : ℝ → ℂ} (e : h =ᵐ[volume.restrict univ] g) :
    ⇑(tensL hX h) =ᵐ[volume.restrict univ] tensF X g := (isL2Op_tens hX).coe_toCLM_of_ae e

theorem coe_tensL {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2) (h : L2 univ) :
    ⇑(tensL hX h) =ᵐ[volume.restrict univ] tensF X h := (isL2Op_tens hX).coe_toCLM h

end TensL

/-! ### The profiles `χ`, `Δ'χ` and the two parts of the gradient -/

/-- `χ` as a complex-valued function. -/
def cplxQ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℂ := χ y

/-- `(χ, 0) ∈ ℂ × ℂ^n`, the profile of the component `∂ₓv ⊗ χ` of the gradient. -/
def headQ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons (χ y : ℂ) fun _ => 0)

/-- `(0, ∇'χ) ∈ ℂ × ℂ^n`, the profile of the component `v ⊗ ∇'χ` of the gradient. -/
def tailQ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons 0 fun j => (dQ χ j y : ℂ))

namespace IsBumpFn

variable {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsBumpFn χ)
include hχ

theorem memLp_cplx : MemLp (cplxQ χ) 2 :=
  (Complex.continuous_ofReal.comp hχ.continuous).memLp_of_hasCompactSupport
    (hχ.hasCompactSupport.comp_left Complex.ofReal_zero)

theorem memLp_lap : MemLp (cplxQ (lapQ χ)) 2 :=
  (Complex.continuous_ofReal.comp hχ.continuous_lapQ).memLp_of_hasCompactSupport
    (hχ.hasCompactSupport_lapQ.comp_left Complex.ofReal_zero)

theorem memLp_head : MemLp (headQ χ) 2 := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Complex.continuous_ofReal.comp hχ.continuous
    · exact continuous_const
  · refine hχ.hasCompactSupport.mono fun y hy h0 => hy ?_
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [headQ, h0]

theorem memLp_tail : MemLp (tailQ χ) 2 := by
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (hχ.continuous_dQ j)
  · refine (hχ.hasCompactSupport.fderiv ℝ).mono fun y hy h0 => hy ?_
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailQ, dQ, h0]

end IsBumpFn

/-! ### Tensoring on `H¹` -/

theorem continuous_head : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) :=
  (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous

variable {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsBumpFn χ)
include hχ

theorem hasFDerivAt_tensF {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (tensF (cplxQ χ) φ)
      (φ (x 0) • (Complex.ofRealCLM.comp ((fderiv ℝ χ (tailL n x)).comp (tailL n)))
        + ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (x 0))).comp
            (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)).smulRight
          (cplxQ χ (tailL n x))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => φ (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (x 0))).comp
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) x :=
    HasFDerivAt.comp (g := φ) x (hφ (x 0)).hasDerivAt.hasFDerivAt
      (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y => cplxQ χ (tailL n y))
      (Complex.ofRealCLM.comp ((fderiv ℝ χ (tailL n x)).comp (tailL n))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hχ.differentiable (tailL n x)).hasFDerivAt.comp x (tailL n).hasFDerivAt)
  exact h1.smul h2

/-- `∇(φ ⊗ χ) = (φ' ⊗ χ, φ ⊗ ∇'χ)`. -/
theorem grad_tensF {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    grad (tensF (cplxQ χ) φ) x = tensF (tailQ χ) φ x + tensF (headQ χ) (deriv φ) x := by
  ext i
  simp only [grad, PiLp.toLp_apply]
  rw [(hasFDerivAt_tensF hχ hφ x).fderiv]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [tensF, tailQ, headQ, cplxQ, tailL_single_zero]
  · simp [tensF, tailQ, headQ, cplxQ, tailL_single_succ, dQ, Fin.succ_ne_zero]

theorem contDiff_tensF {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (tensF (cplxQ χ) φ) :=
  (hφ.comp (EuclideanSpace.proj (0 : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff).smul
      (Complex.ofRealCLM.contDiff.comp ((hχ.contDiff.of_le (by exact_mod_cast le_top)).comp
        (tailL n).contDiff))

theorem hasCompactSupport_tensF {φ : ℝ → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (tensF (cplxQ χ) φ) := by
  refine HasCompactSupport.intro ((hφ.isCompact.prod hχ.hasCompactSupport.isCompact).image
    (insE n).continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨(x 0, tailL n x), ⟨subset_tsupport _ fun h0 => h ?_, subset_tsupport _ fun h0 => h ?_⟩,
    (insE n).apply_symm_apply x⟩
  · simp only at h0
    rw [tensF, h0, zero_smul]
  · simp only at h0
    rw [tensF, cplxQ, h0, Complex.ofReal_zero, smul_zero]

theorem graphMap_tens_mem (p : WithLp 2 (L2 univ × L2 univ)) (hp : p ∈ testGraph univ) :
    graphMap (tensL hχ.memLp_cplx) (tensL hχ.memLp_tail) (tensL hχ.memLp_head) p
      ∈ testGraphΩ (n + 1) univ := by
  obtain ⟨φ, h1, h2, h3, e1, e2⟩ := hp
  refine ⟨tensF (cplxQ χ) φ, contDiff_tensF hχ h1, hasCompactSupport_tensF hχ h2, subset_univ _,
    coe_tensL_of_ae hχ.memLp_cplx e1, ?_⟩
  rw [graphMap_apply]
  filter_upwards [Lp.coeFn_add (tensL hχ.memLp_tail (WithLp.ofLp p).1)
      (tensL hχ.memLp_head (WithLp.ofLp p).2), coe_tensL_of_ae hχ.memLp_tail e1,
    coe_tensL_of_ae hχ.memLp_head e2] with x hx hx1 hx2
  rw [hx, Pi.add_apply, hx1, hx2, grad_tensF hχ (h1.differentiable one_ne_zero)]

/-- Tensoring with `χ`, `v ↦ v ⊗ χ`, from `H¹(ℝ)` to `H¹(ℝ^{n+1})`. -/
def tensV : H10 univ →L[ℂ] H10Ω (n + 1) univ :=
  closureMap (testGraph univ) (testGraphΩ (n + 1) univ)
    (graphMap (tensL hχ.memLp_cplx) (tensL hχ.memLp_tail) (tensL hχ.memLp_head))
    (graphMap_tens_mem hχ)

theorem valΩ_tensV (v : H10 univ) :
    valΩ (n + 1) univ (tensV hχ v) = tensL hχ.memLp_cplx (val univ v) := rfl

/-- `∇(v ⊗ χ) = (∂ₓv ⊗ χ, v ⊗ ∇'χ)`. -/
theorem gradΩ_tensV (v : H10 univ) :
    gradΩ (n + 1) univ (tensV hχ v)
      = tensL hχ.memLp_tail (val univ v) + tensL hχ.memLp_head (dx univ v) := rfl

omit hχ

/-! ### The weak formulation -/

theorem hasCompactSupport_conj_fderiv {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    HasCompactSupport (fun x => conj (fderiv ℝ φ x v)) :=
  (hφc.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])

theorem continuous_conj_fderiv {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : Continuous (fun x => conj (fderiv ℝ φ x v)) :=
  Complex.continuous_conj.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem integrable_tensF_mul {X : EuclideanSpace ℝ (Fin n) → ℂ} (hX : MemLp X 2) {h : ℝ → ℂ}
    (hh : MemLp h 2) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun x => tensF X h x * g x) :=
  (memLp_tensF hX hh).integrable_mul (hg.memLp_of_hasCompactSupport (p := 2) hgc)

/-- A test function restricted to the line `s ↦ (s, y)`. -/
theorem line_test {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun s => φ (insE n (s, y))) ∧ HasCompactSupport (fun s => φ (insE n (s, y))) ∧
      ∀ s, HasDerivAt (fun s => φ (insE n (s, y)))
        (fderiv ℝ φ (insE n (s, y)) (EuclideanSpace.single 0 1)) s := by
  refine ⟨hφ.comp ((insE n).contDiff.comp (contDiff_id.prodMk contDiff_const)), ?_, fun s => ?_⟩
  · obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => hs ?_
    have h1 := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := abs_head_le_norm (insE n (s, y))
    rw [insE_apply_zero] at h2
    exact abs_le.1 (h2.trans h1)
  · have hc : HasDerivAt (fun s : ℝ => insE n (0, y) + s • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) s := by
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).const_add (insE n (0, y))
    have hfun : (fun s => φ (insE n (s, y)))
        = φ ∘ fun s : ℝ => insE n (0, y) + s • EuclideanSpace.single 0 1 := by
      funext s; simp only [Function.comp_apply]; rw [insE_eq]
    rw [hfun]
    have := (hφ.differentiable one_ne_zero
      (insE n (0, y) + s • EuclideanSpace.single 0 1)).hasFDerivAt.comp_hasDerivAt s hc
    rwa [← insE_eq] at this

/-- **The `x₁`-direction**: by Fubini and the identity `-∂ₓq = k` on each line `{x' = y}`,
`∫ (q ⊗ χ) conj(∂₁φ) = ∫ (k ⊗ χ) conj(φ)`. -/
theorem tens_weak_head {X : EuclideanSpace ℝ (Fin n) → ℂ} (hX : MemLp X 2) {q k : L2 univ}
    (h : ∀ z : H10 univ, ⟪dx univ z, q⟫_ℂ = ⟪val univ z, k⟫_ℂ)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, tensF X q x * conj (fderiv ℝ φ x (EuclideanSpace.single 0 1))
      = ∫ x, tensF X k x * conj (φ x) := by
  have hq : MemLp q 2 := by simpa only [Measure.restrict_univ] using Lp.memLp q
  have hk : MemLp k 2 := by simpa only [Measure.restrict_univ] using Lp.memLp k
  have hi1 := integrable_comp_insE_iff.2 (integrable_tensF_mul hX hq
    (continuous_conj_fderiv hφ (EuclideanSpace.single 0 1)) (hasCompactSupport_conj_fderiv hφc _))
  have hi2 := integrable_comp_insE_iff.2 (integrable_tensF_mul hX hk
    (Complex.continuous_conj.comp hφ.continuous) (hφc.comp_left (map_zero _)))
  rw [← integral_comp_insE, ← integral_comp_insE (fun x => tensF X k x * conj (φ x)),
    Measure.volume_eq_prod]
  refine (integral_prod_symm _ hi1).trans (Eq.trans ?_ (integral_prod_symm _ hi2).symm)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  obtain ⟨hψ1, hψc, hψd⟩ := line_test hφ hφc y
  have hψ : IsTestFun univ fun s => φ (insE n (s, y)) := ⟨hψ1, hψc, subset_univ _⟩
  have key := h (ofTest hψ)
  rw [inner_L2_eq, inner_L2_eq] at key
  have e1 : ∫ s in univ, conj (dx univ (ofTest hψ) s) * q s
      = ∫ s, q s * conj (fderiv ℝ φ (insE n (s, y)) (EuclideanSpace.single 0 1)) := by
    rw [← setIntegral_univ (f := fun s => q s * _)]
    refine integral_congr_ae ?_
    filter_upwards [dx_ofTest hψ] with s hs
    rw [hs, (hψd s).deriv, mul_comm]
  have e2 : ∫ s in univ, conj (val univ (ofTest hψ) s) * k s
      = ∫ s, k s * conj (φ (insE n (s, y))) := by
    rw [← setIntegral_univ (f := fun s => k s * _)]
    refine integral_congr_ae ?_
    filter_upwards [val_ofTest hψ] with s hs
    rw [hs, mul_comm]
  rw [e1, e2] at key
  simp only [Function.comp_apply, tensF, insE_apply_zero, tailL_insE, smul_eq_mul]
  calc ∫ s, q s * X y * conj (fderiv ℝ φ (insE n (s, y)) (EuclideanSpace.single 0 1))
      = X y * ∫ s, q s * conj (fderiv ℝ φ (insE n (s, y)) (EuclideanSpace.single 0 1)) := by
        rw [← integral_const_mul]
        congr 1; funext s; ring
    _ = ∫ s, k s * X y * conj (φ (insE n (s, y))) := by
        rw [key, ← integral_const_mul]
        congr 1; funext s; ring

/-- **The `x'`-directions**: integration by parts along `e_{j+1}`, along which `g(x₁)` is
constant: `∫ (g ⊗ ∂ⱼχ) conj(∂_{j+1}φ) = -∫ (g ⊗ ∂ⱼ∂ⱼχ) conj(φ)`. -/
theorem tens_weak_tail (hχ : IsBumpFn χ) {g : ℝ → ℂ} (hg : MemLp g 2) (j : Fin n)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, tensF (cplxQ (dQ χ j)) g x * conj (fderiv ℝ φ x (EuclideanSpace.single j.succ 1))
      = -∫ x, tensF (cplxQ (d2Q χ j)) g x * conj (φ x) := by
  set v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single j.succ 1 with hv
  have hX1 : MemLp (cplxQ (dQ χ j)) 2 :=
    (Complex.continuous_ofReal.comp (hχ.continuous_dQ j)).memLp_of_hasCompactSupport
      ((hχ.hasCompactSupport_dQ j).comp_left Complex.ofReal_zero)
  have hX2 : MemLp (cplxQ (d2Q χ j)) 2 :=
    (Complex.continuous_ofReal.comp (hχ.continuous_d2Q j)).memLp_of_hasCompactSupport
      ((hχ.hasCompactSupport_d2Q j).comp_left Complex.ofReal_zero)
  have hφ' : Continuous fun x => conj (φ x) := Complex.continuous_conj.comp hφ.continuous
  have hφc' : HasCompactSupport fun x => conj (φ x) := hφc.comp_left (map_zero _)
  have hfd : ∀ x, HasLineDerivAt ℝ (tensF (cplxQ (dQ χ j)) g) (tensF (cplxQ (d2Q χ j)) g x) x v := by
    intro x
    have hline : (fun t : ℝ => tensF (cplxQ (dQ χ j)) g (x + t • v))
        = fun t => g (x 0) * (dQ χ j (tailL n x + t • EuclideanSpace.single j 1) : ℂ) := by
      funext t
      have h0 : (x + t • EuclideanSpace.single j.succ (1 : ℝ)) 0 = x 0 := by simp
      simp only [tensF, cplxQ, map_add, map_smul, hv, tailL_single_succ, h0, smul_eq_mul]
    have hc : HasDerivAt (fun t : ℝ => tailL n x + t • EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add (tailL n x)
    have hd := ((hχ.differentiable_dQ j) (tailL n x + (0 : ℝ) • EuclideanSpace.single j 1)
      ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    simp only [zero_smul, add_zero] at hd
    change HasDerivAt (fun t : ℝ => tensF (cplxQ (dQ χ j)) g (x + t • v)) _ 0
    rw [hline]
    exact hd.ofReal_comp.const_mul (g (x 0))
  have hgd : ∀ x, HasLineDerivAt ℝ (fun x => conj (φ x)) (conj (fderiv ℝ φ x v)) x v := by
    intro x
    have h := ((Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      (x := φ x)).comp x ((hφ.differentiable one_ne_zero x).hasFDerivAt)
    exact h.hasLineDerivAt v
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ)
    (integrable_tensF_mul hX2 hg hφ' hφc')
    (integrable_tensF_mul hX1 hg (continuous_conj_fderiv hφ v)
      (hasCompactSupport_conj_fderiv hφc v))
    (integrable_tensF_mul hX1 hg hφ' hφc') (fun x _ => hfd x) (fun x _ => hgd x)
  simpa using key

/-- **The equation on `ℝ^{n+1}`**: if `-∂ₓq = k` on `ℝ`, then
`-div(q ⊗ χ, g ⊗ ∇'χ) = k ⊗ χ - g ⊗ Δ'χ` on `ℝ^{n+1}`, in the weak sense. -/
theorem tens_weak (hχ : IsBumpFn χ) {q g k : L2 univ}
    (h : ∀ z : H10 univ, ⟪dx univ z, q⟫_ℂ = ⟪val univ z, k⟫_ℂ) (w : H10Ω (n + 1) univ) :
    ⟪gradΩ (n + 1) univ w, tensL hχ.memLp_tail g + tensL hχ.memLp_head q⟫_ℂ
      = ⟪valΩ (n + 1) univ w, tensL hχ.memLp_cplx k - tensL hχ.memLp_lap g⟫_ℂ := by
  have hq : MemLp q 2 := by simpa only [Measure.restrict_univ] using Lp.memLp q
  have hk : MemLp k 2 := by simpa only [Measure.restrict_univ] using Lp.memLp k
  have hg : MemLp g 2 := by simpa only [Measure.restrict_univ] using Lp.memLp g
  set Q := tensL hχ.memLp_tail g + tensL hχ.memLp_head q with hQ
  set K := tensL hχ.memLp_cplx k - tensL hχ.memLp_lap g with hK
  set Λ : WithLp 2 (L2Ω (n + 1) univ × L2Ωvec (n + 1) univ) →L⋆[ℂ] ℂ :=
    (innerSLFlip ℂ Q).comp (WithLp.sndL 2 ℂ (L2Ω (n + 1) univ) (L2Ωvec (n + 1) univ)) -
      (innerSLFlip ℂ K).comp (WithLp.fstL 2 ℂ (L2Ω (n + 1) univ) (L2Ωvec (n + 1) univ)) with hΛ
  have hval : ∀ p : WithLp 2 (L2Ω (n + 1) univ × L2Ωvec (n + 1) univ),
      Λ p = ⟪(WithLp.ofLp p).2, Q⟫_ℂ - ⟪(WithLp.ofLp p).1, K⟫_ℂ := fun p => rfl
  have h0 : ∀ p ∈ testGraphΩ (n + 1) univ, Λ p = 0 := by
    rintro p ⟨φ, h1, h2, h3, e1, e2⟩
    have hφ' : Continuous fun x => conj (φ x) := Complex.continuous_conj.comp h1.continuous
    have hφc' : HasCompactSupport fun x => conj (φ x) := h2.comp_left (map_zero _)
    have eQ : ⟪(WithLp.ofLp p).2, Q⟫_ℂ
        = ∫ x, (tensF (cplxQ χ) q x * conj (fderiv ℝ φ x (EuclideanSpace.single 0 1))
          + ∑ j : Fin n, tensF (cplxQ (dQ χ j)) g x
            * conj (fderiv ℝ φ x (EuclideanSpace.single j.succ 1))) := by
      rw [inner_L2Ωvec_eq, ← setIntegral_univ (f := fun x => tensF (cplxQ χ) q x * _ + _)]
      refine integral_congr_ae ?_
      filter_upwards [e2, Lp.coeFn_add (tensL hχ.memLp_tail g) (tensL hχ.memLp_head q),
        coe_tensL hχ.memLp_tail g, coe_tensL hχ.memLp_head q] with x hx hx1 hx2 hx3
      rw [hx, hQ, hx1, Pi.add_apply, hx2, hx3, PiLp.inner_apply, Fin.sum_univ_succ]
      simp [tensF, tailQ, headQ, cplxQ, grad, RCLike.inner_apply]
    have eK : ⟪(WithLp.ofLp p).1, K⟫_ℂ
        = ∫ x, (tensF (cplxQ χ) k x * conj (φ x)
          - ∑ j : Fin n, tensF (cplxQ (d2Q χ j)) g x * conj (φ x)) := by
      rw [inner_L2Ω_eq, ← setIntegral_univ (f := fun x => tensF (cplxQ χ) k x * _ - _)]
      refine integral_congr_ae ?_
      filter_upwards [e1, Lp.coeFn_sub (tensL hχ.memLp_cplx k) (tensL hχ.memLp_lap g),
        coe_tensL hχ.memLp_cplx k, coe_tensL hχ.memLp_lap g] with x hx hx1 hx2 hx3
      rw [hx, hK, hx1, Pi.sub_apply, hx2, hx3, ← Finset.sum_mul]
      simp only [tensF, cplxQ, lapQ, smul_eq_mul, ← Finset.mul_sum, Complex.ofReal_sum]
      ring
    have i1 := integrable_tensF_mul hχ.memLp_cplx hq
      (continuous_conj_fderiv h1 (EuclideanSpace.single 0 1)) (hasCompactSupport_conj_fderiv h2 _)
    have i2 : ∀ j : Fin n, Integrable fun x => tensF (cplxQ (dQ χ j)) g x
        * conj (fderiv ℝ φ x (EuclideanSpace.single j.succ 1)) := fun j =>
      integrable_tensF_mul ((Complex.continuous_ofReal.comp
        (hχ.continuous_dQ j)).memLp_of_hasCompactSupport
          ((hχ.hasCompactSupport_dQ j).comp_left Complex.ofReal_zero)) hg
        (continuous_conj_fderiv h1 _) (hasCompactSupport_conj_fderiv h2 _)
    have i3 := integrable_tensF_mul hχ.memLp_cplx hk hφ' hφc'
    have i4 : ∀ j : Fin n, Integrable fun x => tensF (cplxQ (d2Q χ j)) g x * conj (φ x) :=
      fun j => integrable_tensF_mul ((Complex.continuous_ofReal.comp
        (hχ.continuous_d2Q j)).memLp_of_hasCompactSupport
          ((hχ.hasCompactSupport_d2Q j).comp_left Complex.ofReal_zero)) hg hφ' hφc'
    rw [hval, eQ, eK, integral_add i1 (integrable_finsetSum _ fun j _ => i2 j),
      integral_sub i3 (integrable_finsetSum _ fun j _ => i4 j),
      integral_finsetSum _ fun j _ => i2 j, integral_finsetSum _ fun j _ => i4 j,
      tens_weak_head hχ.memLp_cplx h h1 h2,
      Finset.sum_congr rfl fun j _ => tens_weak_tail hχ hg j h1 h2, Finset.sum_neg_distrib]
    ring
  have := eq_zero_of_testGraphΩ Λ h0 w
  rwa [hval, sub_eq_zero] at this

/-! ### The projection `P_χ` -/

/-- `‖χ‖²_{L²(ℝ^n)}`. -/
def massQ (χ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := ∫ y, χ y ^ 2

theorem inner_tensL (hχ : IsBumpFn χ) (g h : L2 univ) :
    ⟪tensL hχ.memLp_cplx g, tensL hχ.memLp_cplx h⟫_ℂ = (massQ χ : ℂ) * ⟪g, h⟫_ℂ := by
  rw [inner_L2Ω_eq, inner_L2_eq]
  have e : ∫ x in univ, conj (tensL hχ.memLp_cplx g x) * tensL hχ.memLp_cplx h x
      = ∫ x, conj (g (x 0)) * h (x 0) * ((χ (tailL n x) ^ 2 : ℝ) : ℂ) := by
    rw [← setIntegral_univ (f := fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      conj (g (x 0)) * h (x 0) * ((χ (tailL n x) ^ 2 : ℝ) : ℂ))]
    refine integral_congr_ae ?_
    filter_upwards [coe_tensL hχ.memLp_cplx g, coe_tensL hχ.memLp_cplx h] with x h1 h2
    rw [h1, h2]
    simp only [tensF, cplxQ, smul_eq_mul, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have e' : ∫ y, ((χ y ^ 2 : ℝ) : ℂ) = (massQ χ : ℂ) := integral_ofReal
  rw [e, ← integral_comp_insE]
  simp only [insE_apply_zero, tailL_insE]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun s => conj (g s) * h s)
    (fun y => ((χ y ^ 2 : ℝ) : ℂ)), e', mul_comm, setIntegral_univ]

/-- The operator `P_χ : L²(ℝ^{n+1}) → L²(ℝ)`, `P_χΨ(x₁) = ‖χ‖⁻² ∫ Ψ(x₁,x')χ(x') dx'`
(`coe_projL`).  It is `‖χ‖⁻²` times the adjoint of `h ↦ h ⊗ χ`. -/
def projL (hχ : IsBumpFn χ) : L2Ω (n + 1) univ →L[ℂ] L2 univ :=
  ((massQ χ : ℂ)⁻¹) • ContinuousLinearMap.adjoint (tensL hχ.memLp_cplx)

/-- `P_χ(h ⊗ χ) = h` for `χ ≠ 0`. -/
theorem projL_tensL (hχ : IsBumpFn χ) (h0 : massQ χ ≠ 0) (h : L2 univ) :
    projL hχ (tensL hχ.memLp_cplx h) = h := by
  refine ext_inner_left ℂ fun g => ?_
  rw [projL, smul_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    inner_tensL hχ,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 h0)]

/-- `P_χΨ(x₁) = ‖χ‖⁻² ∫ Ψ(x₁,x')χ(x') dx'` for almost every `x₁`. -/
theorem coe_projL (hχ : IsBumpFn χ) (Ψ : L2Ω (n + 1) univ) :
    ∀ᵐ s : ℝ, projL hχ Ψ s = (massQ χ : ℂ)⁻¹ * ∫ y, Ψ (insE n (s, y)) * (χ y : ℂ) := by
  have hΨ : MemLp Ψ 2 := by simpa only [Measure.restrict_univ] using Lp.memLp Ψ
  have hP : MemLp (projL hχ Ψ) 2 := by
    simpa only [Measure.restrict_univ] using Lp.memLp (projL hχ Ψ)
  -- for every set `A` of finite measure, `1_A ⊗ χ` times `Ψ` is integrable
  have hint : ∀ A : Set ℝ, MeasurableSet A → volume A < ⊤ →
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        A.indicator (fun _ => (1 : ℂ)) p.1 * (Ψ (insE n p) * (χ p.2 : ℂ))) (volume.prod volume) := by
    intro A hA hAf
    have h1 : MemLp (A.indicator fun _ => (1 : ℂ)) 2 volume :=
      memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hAf.ne)
    refine (integrable_comp_insE_iff.2 ((memLp_tensF hχ.memLp_cplx h1).integrable_mul hΨ)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Pi.mul_apply, tensF, cplxQ, insE_apply_zero, tailL_insE,
      smul_eq_mul]
    ring
  have hslice : ∀ A : Set ℝ, ∀ s, ∫ y, A.indicator (fun _ => (1 : ℂ)) s * (Ψ (insE n (s, y))
      * (χ y : ℂ)) = A.indicator (fun s => ∫ y, Ψ (insE n (s, y)) * (χ y : ℂ)) s := by
    intro A s
    by_cases hs : s ∈ A <;> simp [hs]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun A hA hAf => ?_) (fun A hA hAf => ?_)
    fun A hA hAf => ?_
  · have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf.ne
    exact (hP.restrict A).integrable one_le_two
  · refine Integrable.const_mul ?_ _
    have := (hint A hA hAf).integral_prod_left
    simp only [hslice] at this
    exact (integrable_indicator_iff hA).1 this
  · have h1 : MemLp (A.indicator fun _ => (1 : ℂ)) 2 (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hAf.ne)
    have e1 : ∫ s in A, projL hχ Ψ s = ⟪h1.toLp _, projL hχ Ψ⟫_ℂ := by
      rw [inner_L2_eq, ← integral_indicator hA, ← setIntegral_univ (f := A.indicator _)]
      refine integral_congr_ae ?_
      filter_upwards [h1.coeFn_toLp] with s hs
      rw [hs]
      by_cases hsA : s ∈ A <;> simp [hsA]
    have e2 : ⟪tensL hχ.memLp_cplx (h1.toLp _), Ψ⟫_ℂ
        = ∫ s in A, ∫ y, Ψ (insE n (s, y)) * (χ y : ℂ) := by
      rw [inner_L2Ω_eq, ← integral_indicator hA]
      simp only [← hslice]
      rw [← integral_prod _ (hint A hA hAf)]
      have e3 : ∫ x in univ, conj (tensL hχ.memLp_cplx (h1.toLp _) x) * Ψ x
          = ∫ x, tensF (cplxQ χ) (A.indicator fun _ => (1 : ℂ)) x * Ψ x := by
        rw [← setIntegral_univ (f := fun x => tensF (cplxQ χ) _ x * Ψ x)]
        refine integral_congr_ae ?_
        filter_upwards [coe_tensL_of_ae hχ.memLp_cplx h1.coeFn_toLp] with x hx
        rw [hx]
        simp only [tensF, cplxQ, smul_eq_mul, map_mul, Complex.conj_ofReal]
        by_cases hsA : x 0 ∈ A <;> simp [hsA]
      rw [e3, ← integral_comp_insE, Measure.volume_eq_prod]
      congr 1
      funext p
      simp only [tensF, cplxQ, insE_apply_zero, tailL_insE, smul_eq_mul]
      ring
    rw [e1, projL, smul_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, e2,
      integral_const_mul]

end LionsC12
