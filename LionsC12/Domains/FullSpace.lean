module

public import LionsC12.Domains.Tensor
public import LionsC12.Domains.WeakSolution
public import LionsC12.Transfer.Line

/-!
# Proposition 6.3: counterexamples in full space

Let `χ ∈ C_c^∞(ℝ^n)` be real-valued and nonzero.  On `ℝ^{n+1}`, with `x = (x₁,x')`, set
`U = ũ ⊗ χ`, `𝔅(t,x) = 𝔞(t,x₁) Id` and `F = f̃ ⊗ χ - 𝔞ũ ⊗ Δ'χ`.

* `isWeakSol_full` — `∂ₜU - div(𝔅∇U) = F`, with `U ∈ C([0,1];H¹) ∩ W^{1,1}(0,1;L²)`,
  `∂ₜU = ∂ₜũ ⊗ χ` and `F ∈ C([0,1];L²)`: tensoring with `χ` is bounded on these spaces, and the
  equation is `tens_weak` applied to the equation on the line (`weak_line`);
* `not_memLp_utT` — `∂ₜU ∉ L²(0,1;L²(ℝ^{n+1}))`, since `P_χ(∂ₜU) = ∂ₜũ`;
* `fullspace_counterexample` — **Proposition 6.3**.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal

variable (D : Cutoffs) {n : ℕ} {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsBumpFn χ)

/-! ### The functions -/

/-- `𝔞(t)u(t) ∈ H`. -/
def auH (ε t : ℝ) : L2 Iπ := mulL2 (a D ε t) (continuous_a_x D ε t) (val Iπ (uV D ε t))

theorem auH_eq (ε t : ℝ) : auH D ε t
    = toL2c (fun x => a D ε t x * u D ε t x)
      ((continuous_a_x D ε t).mul (continuous_u_x D ε t)) := by
  rw [auH, val_uV, mulL2_toL2c]

theorem continuous_auH {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Continuous (auH D ε) :=
  continuous_mulL2_a D hε0 hε1 ((val Iπ).continuous.comp (continuous_uV D hε0))

/-- The coefficient `𝔞(t,x₁)`. -/
def bT (n : ℕ) (ε t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := a D ε t (x 0)

/-- `U(t) = ũ(t) ⊗ χ ∈ H¹(ℝ^{n+1})`. -/
def uT (ε t : ℝ) : H10Ω (n + 1) univ := tensV hχ (uL D ε t)

/-- `∂ₜU(t) = ∂ₜũ(t) ⊗ χ ∈ L²(ℝ^{n+1})`. -/
def utT (ε t : ℝ) : L2Ω (n + 1) univ := tensL hχ.memLp_cplx (E0 (utH D ε t))

/-- `F(t) = f̃(t) ⊗ χ - 𝔞(t)ũ(t) ⊗ Δ'χ ∈ L²(ℝ^{n+1})`. -/
def fT (ε t : ℝ) : L2Ω (n + 1) univ :=
  tensL hχ.memLp_cplx (fL D ε t) - tensL hχ.memLp_lap (E0 (auH D ε t))

/-- The flux `𝔅(t)∇U(t) = (𝔞∂ₓũ ⊗ χ, 𝔞ũ ⊗ ∇'χ) ∈ L²(ℝ^{n+1};ℂ^{n+1})`. -/
def qT (ε t : ℝ) : L2Ωvec (n + 1) univ :=
  tensL hχ.memLp_tail (E0 (auH D ε t)) + tensL hχ.memLp_head (E0 (qH D ε t))

/-! ### The equation -/

theorem indicator_mul_a (ε t : ℝ) (g : ℝ → ℂ) (s : ℝ) :
    Iπ.indicator (fun x => (a D ε t x : ℂ) * g x) s = (a D ε t s : ℂ) * Iπ.indicator g s := by
  by_cases hs : s ∈ Iπ <;> simp [hs]

theorem coe_qT (ε t : ℝ) : ⇑(qT D hχ ε t) =ᵐ[volume.restrict univ]
    fun x => (bT D n ε t x : ℂ) • gradΩ (n + 1) univ (uT D hχ ε t) x := by
  have e1 := coe_E0_of_ae (coe_mulL2 (continuous_a_x D ε t) (val Iπ (uV D ε t)))
  have e2 := coe_E0_of_ae (coe_mulL2 (continuous_a_x D ε t) (dx Iπ (uV D ε t)))
  have e3 := coe_E0_of_ae (ae_eq_refl (val Iπ (uV D ε t)))
  have e4 := coe_E0_of_ae (ae_eq_refl (dx Iπ (uV D ε t)))
  rw [uT, gradΩ_tensV, uL, val_E0V, dx_E0V]
  filter_upwards [Lp.coeFn_add (tensL hχ.memLp_tail (E0 (auH D ε t)))
      (tensL hχ.memLp_head (E0 (qH D ε t))), coe_tensL_of_ae hχ.memLp_tail e1,
    coe_tensL_of_ae hχ.memLp_head e2, Lp.coeFn_add (tensL hχ.memLp_tail (E0 (val Iπ (uV D ε t))))
      (tensL hχ.memLp_head (E0 (dx Iπ (uV D ε t)))), coe_tensL_of_ae hχ.memLp_tail e3,
    coe_tensL_of_ae hχ.memLp_head e4] with x h1 h2 h3 h4 h5 h6
  rw [qT, h1, h4, Pi.add_apply, Pi.add_apply, auH, h2, qH, h3, h5, h6, smul_add]
  simp only [tensF, indicator_mul_a, bT, mul_smul]

/-- `-div(𝔅∇U) = F - ∂ₜU`. -/
theorem weak_full (ε t : ℝ) (w : H10Ω (n + 1) univ) :
    ⟪gradΩ (n + 1) univ w, qT D hχ ε t⟫_ℂ
      = ⟪valΩ (n + 1) univ w, fT D hχ ε t - utT D hχ ε t⟫_ℂ := by
  rw [qT, tens_weak hχ (weak_line D ε t) w]
  congr 1
  rw [fT, utT, fL, ← utH_add_AuH, map_add, map_add]
  abel

theorem isWeakSol_full {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsWeakSol univ (bT D n ε) (fT D hχ ε) (uT D hχ ε) (utT D hχ ε) (qT D hχ ε) where
  continuous_U := (tensV hχ).continuous.comp (continuous_uL D hε0)
  continuous_F := ((tensL hχ.memLp_cplx).continuous.comp (continuous_fL D hε0)).sub
    ((tensL hχ.memLp_lap).continuous.comp (E0.continuous.comp (continuous_auH D hε0 hε1)))
  continuous_Q := ((tensL hχ.memLp_tail).continuous.comp
      (E0.continuous.comp (continuous_auH D hε0 hε1))).add
    ((tensL hχ.memLp_head).continuous.comp (E0.continuous.comp (continuous_qH D hε0 hε1)))
  zero := by rw [uT, uL_zero, map_zero]
  integrableOn := (tensL hχ.memLp_cplx).integrable_comp (integrableOn_E0_utH D hε0)
  hasWeakDeriv := HasWeakDeriv.map (hasWeakDeriv_val_uL D hε0)
    (integrableOn_of_continuousOn_Icc
      ((val univ).continuous.comp (continuous_uL D hε0)).continuousOn)
    (integrableOn_E0_utH D hε0) ((tensL hχ.memLp_cplx).restrictScalars ℝ)
  flux := coe_qT D hχ ε
  weak := weak_full D hχ ε

/-! ### The failure of maximal regularity -/

include hχ in
theorem massQ_ne_zero (h0 : χ ≠ 0) : massQ χ ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hc : HasCompactSupport fun y => χ y ^ 2 :=
    hχ.hasCompactSupport.comp_left (g := fun s : ℝ => s ^ 2) (by simp)
  exact ((hχ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (fun y => sq_nonneg _) (x := y) (pow_ne_zero 2 hy)).ne'

/-- **`∂ₜU ∉ L²(0,1;L²(ℝ^{n+1}))`**: otherwise `∂ₜũ = P_χ(∂ₜU)` would belong to
`L²(0,1;L²(ℝ))`, in contradiction to Proposition 6.2. -/
theorem not_memLp_utT (h0 : χ ≠ 0) {ε : ℝ} (hε0 : 0 < ε) :
    ¬ MemLp (utT D hχ ε) 2 (volume.restrict (Ioo 0 1)) := by
  intro h
  refine not_memLp_E0_utH D hε0 ((memLp_congr_ae (Eventually.of_forall fun t => ?_)).1
    ((projL hχ).comp_memLp' h))
  exact projL_tensL hχ (massQ_ne_zero hχ h0) _

/-! ### Real-valuedness -/

theorem ae_eq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    (hh : ∀ᵐ s ∂μ, (h s).im = 0) : h =ᵐ[μ] fun s => ((h s).re : ℂ) := by
  filter_upwards [hh] with s hs
  exact Complex.ext rfl hs

theorem im_tensL {X : EuclideanSpace ℝ (Fin n) → ℝ} (hX : MemLp (cplxQ X) 2) {h : L2 univ}
    (hh : ∀ᵐ s ∂(volume.restrict univ), (h s).im = 0) :
    ∀ᵐ x ∂(volume.restrict (univ : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      ((tensL hX h : L2Ω (n + 1) univ) x).im = 0 := by
  filter_upwards [coe_tensL_of_ae hX (ae_eq_ofReal hh)] with x hx
  rw [hx, tensF, cplxQ, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem im_E0 {h : L2 Iπ} (hh : ∀ᵐ s ∂(volume.restrict Iπ), (h s).im = 0) :
    ∀ᵐ s ∂(volume.restrict univ), (E0 h s).im = 0 := by
  filter_upwards [coe_E0_of_ae (ae_eq_ofReal hh)] with s hs
  rw [hs]
  by_cases hs : s ∈ Iπ <;> simp [hs]

theorem im_uT (ε t : ℝ) :
    ∀ᵐ x ∂(volume.restrict univ), (valΩ (n + 1) univ (uT D hχ ε t) x).im = 0 := by
  rw [uT, valΩ_tensV, uL, val_E0V, val_uV]
  exact im_tensL _ (im_E0 (im_toL2c _))

theorem im_fT (ε t : ℝ) : ∀ᵐ x ∂(volume.restrict univ), (fT D hχ ε t x).im = 0 := by
  have h1 := im_tensL hχ.memLp_cplx (im_E0 (im_fH D ε t))
  have h2 : ∀ᵐ x ∂(volume.restrict univ), (tensL hχ.memLp_lap (E0 (auH D ε t)) x).im = 0 := by
    rw [auH_eq]
    exact im_tensL hχ.memLp_lap (im_E0 (im_toL2c _))
  filter_upwards [h1, h2, Lp.coeFn_sub (tensL hχ.memLp_cplx (fL D ε t))
    (tensL hχ.memLp_lap (E0 (auH D ε t)))] with x hx1 hx2 hx3
  rw [fT, hx3, Pi.sub_apply, Complex.sub_im, hx2, fL, hx1, sub_zero]

/-! ### The coefficient -/

theorem norm_smul_id {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))] (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ = |c| := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

theorem isSelfAdjoint_smul_id {d : ℕ} (c : ℝ) :
    IsSelfAdjoint (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine (IsSelfAdjoint.all c).smul ?_
  show star (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]

theorem isoCoeff_sub {d : ℕ} (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isoCoeff 𝔟 t x - isoCoeff 𝔟 s x
      = (𝔟 t x - 𝔟 s x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  exact (sub_smul _ _ _).symm

theorem inner_isoCoeff {d : ℕ} (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ⟪isoCoeff 𝔟 t x ξ, ξ⟫_ℝ = 𝔟 t x * ‖ξ‖ ^ 2 := by
  simp [isoCoeff, real_inner_smul_left]

theorem continuous_bT_x (ε t : ℝ) : Continuous (bT D n ε t) :=
  (continuous_a_x D ε t).comp continuous_head

theorem isBoundedCoeffΩ_bT {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ) :
    IsBoundedCoeffΩ (bT D n ε) t (481 / 480) where
  measurable := (continuous_bT_x D ε t).measurable
  bound _ := abs_a_le D hε0 hε1 _ _

/-- **Proposition 6.3** (counterexamples in full space), for `ℝ^{n+1}` and any real-valued
`χ ∈ C_c^∞(ℝ^n)`, `χ ≠ 0`.  For `0 < ε ≤ 1` the matrix `𝔅(t,x) = 𝔞(t,x₁) Id` is real symmetric,
measurable, bounded, uniformly elliptic and belongs to `C^{0,1/2}([0,1];L^∞(ℝ^{n+1}))`; the
forcing `F ∈ L²(0,1;L²(ℝ^{n+1}))` is real-valued; `U` is the unique Lions variational solution
with `U(0) = 0`; and `∂ₜU ∉ L²(0,1;L²(ℝ^{n+1}))`. -/
theorem fullspace_counterexample_of (h0 : χ ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (Function.uncurry (bT D n ε)) ∧
    (∀ t x, IsSelfAdjoint (isoCoeff (bT D n ε) t x)) ∧
    (∀ t x, ‖isoCoeff (bT D n ε) t x‖ ≤ 481 / 480) ∧
    (∀ t x (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      479 / 480 * ‖ξ‖ ^ 2 ≤ ⟪isoCoeff (bT D n ε) t x ξ, ξ⟫_ℝ) ∧
    (∃ C : ℝ, ∀ s t, eLpNorm (fun x => isoCoeff (bT D n ε) t x - isoCoeff (bT D n ε) s x) ∞ volume
      ≤ ENNReal.ofReal (C * |t - s| ^ (1 / 2 : ℝ))) ∧
    MemLp (fT D hχ ε) 2 (volume.restrict (Ioo 0 1)) ∧
    (∀ t, ∀ᵐ x ∂(volume.restrict univ), (fT D hχ ε t x).im = 0) ∧
    IsLionsSolutionΩ (n + 1) univ (bT D n ε) (fT D hχ ε) (uT D hχ ε) ∧
    (∀ W : ℝ → H10Ω (n + 1) univ, IsLionsSolutionΩ (n + 1) univ (bT D n ε) (fT D hχ ε) W →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), W t = uT D hχ ε t) ∧
    ¬ ∃ g : ℝ → L2Ω (n + 1) univ, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
      HasWeakDeriv (fun t => ofH10Ω (n + 1) univ (uT D hχ ε t))
        (fun t => ofL2Ω (n + 1) univ (g t)) := by
  have hs := isWeakSol_full D hχ hε0.le hε1
  refine ⟨?_, fun t x => isSelfAdjoint_smul_id _, fun t x => ?_, fun t x ξ => ?_,
    ⟨2 * |ε| * Cβ D, fun s t => ?_⟩, memLp_of_continuousOn_Icc hs.continuous_F.continuousOn,
    im_fT D hχ ε, hs.isLionsSolutionΩ, fun W hW => ?_,
    hs.not_exists_L2_hasWeakDeriv isOpen_univ (not_memLp_utT D hχ h0 hε0)⟩
  · exact ((continuous_a D ε).comp
      (continuous_fst.prodMk (continuous_head.comp continuous_snd))).measurable
  · rw [isoCoeff, norm_smul_id]
    exact abs_a_le D hε0.le hε1 _ _
  · rw [inner_isoCoeff]
    exact mul_le_mul_of_nonneg_right (a_ge D hε0.le hε1 _ _) (sq_nonneg _)
  · have hm : AEStronglyMeasurable (fun x => isoCoeff (bT D n ε) t x - isoCoeff (bT D n ε) s x) := by
      refine Continuous.aestronglyMeasurable ?_
      simp only [isoCoeff_sub]
      exact ((continuous_bT_x D ε t).sub (continuous_bT_x D ε s)).smul continuous_const
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    rw [isoCoeff_sub, norm_smul_id, ← Real.sqrt_eq_rpow]
    exact abs_a_sub_le D ε s t (x 0)
  · exact isLionsSolutionΩ_unique isOpen_univ (isBoundedCoeffΩ_bT D hε0.le hε1)
      (fun t x => a_nonneg D hε0.le hε1 _ _) hW hs.isLionsSolutionΩ

/-- A smooth bump on `ℝ^n`, equal to `1` on the ball of radius `1/4` and supported in the closed
ball of radius `1/2`. -/
def bumpE (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem isBumpFn_bumpE (n : ℕ) : IsBumpFn (bumpE n) where
  contDiff := (bumpE n).contDiff
  hasCompactSupport := (bumpE n).hasCompactSupport

theorem bumpE_ne_zero (n : ℕ) : ⇑(bumpE n) ≠ 0 := fun h => by
  have h1 : bumpE n 0 = 1 := (bumpE n).one_of_mem_closedBall (by simp [bumpE])
  rw [h] at h1
  exact zero_ne_one h1

/-- **Proposition 6.3** (counterexamples in full space): on `ℝ^d`, `d ≥ 2`, there are a scalar
`𝔞` such that the isotropic matrix `𝔅_d(t,x) = 𝔞(t,x₁) Id_d` is real symmetric, bounded, uniformly
elliptic and belongs to `C^{0,1/2}([0,1];L^∞(ℝ^d))`, a real-valued `F ∈ L²(0,1;L²(ℝ^d))` and a
unique Lions variational solution `U` with `U(0) = 0`, for which `∂ₜU ∉ L²(0,1;L²(ℝ^d))`. -/
theorem fullspace_counterexample (d : ℕ) (hd : 2 ≤ d) :
    ∃ (𝔞 : ℝ → ℝ → ℝ) (F : ℝ → L2Ω d univ) (U : ℝ → H10Ω d univ),
      let 𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x => 𝔞 t (x ⟨0, by omega⟩)
      Measurable (Function.uncurry 𝔟) ∧
      (∀ t x, IsSelfAdjoint (isoCoeff 𝔟 t x)) ∧
      (∃ Λ : ℝ, ∀ t x, ‖isoCoeff 𝔟 t x‖ ≤ Λ) ∧
      (∃ lam : ℝ, 0 < lam ∧ ∀ t x (ξ : EuclideanSpace ℝ (Fin d)),
        lam * ‖ξ‖ ^ 2 ≤ ⟪isoCoeff 𝔟 t x ξ, ξ⟫_ℝ) ∧
      (∃ C : ℝ, ∀ s t, eLpNorm (fun x => isoCoeff 𝔟 t x - isoCoeff 𝔟 s x) ∞ volume
        ≤ ENNReal.ofReal (C * |t - s| ^ (1 / 2 : ℝ))) ∧
      MemLp F 2 (volume.restrict (Ioo 0 1)) ∧
      (∀ t, ∀ᵐ x ∂(volume.restrict univ), (F t x).im = 0) ∧
      IsLionsSolutionΩ d univ 𝔟 F U ∧
      (∀ W : ℝ → H10Ω d univ, IsLionsSolutionΩ d univ 𝔟 F W →
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), W t = U t) ∧
      ¬ ∃ g : ℝ → L2Ω d univ, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
        HasWeakDeriv (fun t => ofH10Ω d univ (U t)) (fun t => ofL2Ω d univ (g t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨D⟩ := Cutoffs.nonempty
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fullspace_counterexample_of D (isBumpFn_bumpE n)
    (bumpE_ne_zero n) one_pos le_rfl
  exact ⟨a D 1, fT D (isBumpFn_bumpE n) 1, uT D (isBumpFn_bumpE n) 1, h1, h2, ⟨_, h3⟩,
    ⟨479 / 480, by norm_num, h4⟩, h5, h6⟩

end LionsC12
