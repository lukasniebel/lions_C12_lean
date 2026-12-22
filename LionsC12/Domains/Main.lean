module

public import LionsC12.Domains.Coefficient

/-!
# The solution on a domain

The localised solution in the proof of Corollary 1.2 of the paper.  Let `W = ũ ⊗ χ` be the
solution on `ℝ^{n+1}` of Proposition 6.3, with `χ ∈ C_c^∞(Q')`, `Q' = (-1,1)^n`.

* `boxK n` — the compact set `K = [0,π] × [-1,1]^n`, which contains the supports of `W(s)` and of
  `∂ₛW(s)` for every `s` (`isLocalised_full`); both vanish for `s ∉ (1/8,7/8)`;
* `exists_scale` — every nonempty open `Ω` contains a set `x₀ + rK`, `0 < r ≤ 1`;
* `DomainClauses` — the conjunction of the clauses of Corollary 1.2, verbatim from the statement
  of `LionsC12Challenge.lions_counterexample_domain`;
* `domainClauses_of_params` — `U(t,x) = W(r⁻²t, r⁻¹(x - x₀))` and
  `F(t,x) = r⁻²G(r⁻²t, r⁻¹(x - x₀))` satisfy them, if `ε/480 + 2εC_β/r < δ`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal

/-! ### The set `K` -/

/-- `K = [0,π] × [-1,1]^n ⊂ ℝ^{n+1}`; for `n = 0` this is `[0,π]`. -/
def boxK (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | z 0 ∈ Icc 0 π ∧ ∀ j : Fin n, z j.succ ∈ Icc (-1 : ℝ) 1}

theorem isCompact_boxK (n : ℕ) : IsCompact (boxK n) := by
  have h : IsCompact (univ.pi (Fin.cons (Icc 0 π) fun _ => Icc (-1) 1 : Fin (n + 1) → Set ℝ)) :=
    isCompact_univ_pi (Fin.cases isCompact_Icc fun _ => isCompact_Icc)
  convert (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.isCompact_preimage.2 h using 1
  ext z
  simp only [boxK, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_succ]
  rfl

theorem single_mem_boxK {n : ℕ} {z₁ : ℝ} (h : z₁ ∈ Ioo 0 π) :
    EuclideanSpace.single 0 z₁ ∈ boxK n := by
  refine ⟨?_, fun j => ?_⟩
  · simpa using Ioo_subset_Icc_self h
  · simp [Fin.succ_ne_zero]

/-- For a compact set `K` and a nonempty open set `Ω` there are `x₀` and `0 < r ≤ 1` with
`x₀ + rK ⊂ Ω`. -/
theorem exists_scale {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hK : IsCompact K) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ ∀ z ∈ K, x₀ + r • z ∈ Ω := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_lt
  refine ⟨x₀, min 1 (ρ / R), lt_min one_pos (by positivity), min_le_left _ _, fun z hz => ?_⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc min 1 (ρ / R) * ‖z‖ ≤ ρ / R * ‖z‖ := by gcongr; exact min_le_right _ _
    _ < ρ / R * R := by gcongr; exact hKR z hz
    _ = ρ := by field_simp

/-! ### The supports of `W` and `∂ₛW` -/

variable (D : Cutoffs) {n : ℕ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}

theorem uV_eq_zero_of_time (ε : ℝ) {t : ℝ} (ht : t ∉ Ioo (1 / 8 : ℝ) (7 / 8)) :
    uV D ε t = 0 := by
  have hρ : D.ρ t = 0 := by
    by_contra h; exact ht (D.ρ_supp t h)
  have : ∀ j, vV D ε j t = 0 := fun j =>
    vV_eq_zero D ε (ηj_eq_zero_of_notMem D (notMem_I_of_time ht j))
  rw [uV, hρ, zero_smul, zero_add]
  simp [this]

theorem utH_eq_zero_of_time (ε : ℝ) {t : ℝ} (ht : t ∉ Ioo (1 / 8 : ℝ) (7 / 8)) :
    utH D ε t = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coe_toL2c (continuous_ut_x D ε t)] with x hx
  rw [utH, hx, ut_eq_zero_of_time D ε ht, Complex.ofReal_zero]; rfl

/-- `E₀h ⊗ X` is supported in `K = [0,π] × [-1,1]^n` if `X` vanishes off `[-1,1]^n`. -/
theorem tensL_E0_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {X : EuclideanSpace ℝ (Fin n) → G} (hX : MemLp X 2)
    (h0 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → X y = 0) (h : L2 Iπ) :
    ∀ᵐ z ∂(volume.restrict (univ : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      z ∉ boxK n → (tensL hX (E0 h) :
        Lp G 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))))) z = 0 := by
  filter_upwards [coe_tensL_of_ae hX (coe_E0_of_ae (ae_eq_refl h))] with z hz hzK
  rw [hz, tensF]
  by_cases h1 : z 0 ∈ Iπ
  · rw [h0 _ fun h2 => hzK ⟨Ioo_subset_Icc_self h1, h2⟩, smul_zero]
  · rw [indicator_of_notMem h1, zero_smul]

/-- `W(s)`, `∇W(s)` and `∂ₛW(s)` are supported in `K` for every `s`, and vanish for
`s ∉ (1/8,7/8)`. -/
theorem isLocalised_full (hχ : IsBumpFn χ)
    (hs : tsupport χ ⊆ {y | ∀ j, y j ∈ Ioo (-1 : ℝ) 1}) (ε : ℝ) :
    IsLocalised (boxK n) (uT D hχ ε) (utT D hχ ε) := by
  have hout : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → y ∉ tsupport χ := fun y hy h =>
    hy fun j => Ioo_subset_Icc_self (hs h j)
  have h1 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (hout y hy)
  have h2 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → fderiv ℝ χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hout y hy (tsupport_fderiv_subset ℝ h)
  have k1 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → cplxQ χ y = 0 := fun y hy => by
    rw [cplxQ, h1 y hy, Complex.ofReal_zero]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s => tensL_E0_eq_zero hχ.memLp_cplx k1 _,
    fun s => ?_, fun s => tensL_E0_eq_zero hχ.memLp_cplx k1 _⟩
  · rw [uT, uL, uV_eq_zero_of_time D ε hs, map_zero, map_zero]
  · rw [utT, utH_eq_zero_of_time D ε hs, map_zero, map_zero]
  · rw [uT, gradΩ_tensV, uL, val_E0V, dx_E0V]
    have k2 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → tailQ χ y = 0 := fun y hy => by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailQ, dQ, h2 y hy]
    have k3 : ∀ y, (¬ ∀ j, y j ∈ Icc (-1 : ℝ) 1) → headQ χ y = 0 := fun y hy => by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [headQ, h1 y hy]
    filter_upwards [Lp.coeFn_add (tensL hχ.memLp_tail (E0 (val Iπ (uV D ε s))))
        (tensL hχ.memLp_head (E0 (dx Iπ (uV D ε s)))),
      tensL_E0_eq_zero hχ.memLp_tail k2 (val Iπ (uV D ε s)),
      tensL_E0_eq_zero hχ.memLp_head k3 (dx Iπ (uV D ε s))] with z z1 z2 z3 hz
    rw [z1, Pi.add_apply, z2 hz, z3 hz, add_zero]

theorem tsupport_bumpE_subset (n : ℕ) :
    tsupport (bumpE n) ⊆ {y | ∀ j, y j ∈ Ioo (-1 : ℝ) 1} := by
  intro y hy j
  rw [(bumpE n).tsupport_eq, mem_closedBall_zero_iff] at hy
  have h1 : |y j| ≤ ‖y‖ := PiLp.norm_apply_le y j
  have h2 : ‖y‖ ≤ 1 / 2 := hy
  exact abs_lt.1 (by linarith)

/-! ### Real-valuedness -/

theorem im_pullL {d : ℕ} {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {h : L2Ω d univ}
    (hh : ∀ᵐ z ∂(volume.restrict univ), (h z).im = 0) :
    ∀ᵐ x ∂(volume.restrict Ω), ((pullL hr x₀ Ω h : L2Ω d Ω) x).im = 0 := by
  filter_upwards [coe_pullL_of_ae hr x₀ Ω (ae_eq_ofReal hh)] with x hx
  rw [hx, Complex.ofReal_im]

theorem im_pullT {d : ℕ} {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {h : ℝ → L2Ω d univ}
    (hh : ∀ t, ∀ᵐ z ∂(volume.restrict univ), (h t z).im = 0) (t : ℝ) :
    ∀ᵐ x ∂(volume.restrict Ω), (pullT hr x₀ Ω h t x).im = 0 := by
  filter_upwards [im_pullL hr x₀ Ω (hh (t / r ^ 2)),
    Lp.coeFn_smul ((r : ℂ) ^ 2)⁻¹ (pullL hr x₀ Ω (h (t / r ^ 2)))] with x h1 h2
  rw [pullT, h2, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul, h1, mul_zero]

/-! ### The clauses of Corollary 1.2 -/

/-- The clauses of Corollary 1.2 (verbatim from `LionsC12Challenge.lions_counterexample_domain`)
for given `𝔟`, `F`, `U`, `U'`. -/
def DomainClauses (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → L2Ω d Ω) (U : ℝ → H10Ω d Ω)
    (U' : ℝ → Hm1Ω d Ω) : Prop :=
      Measurable (Function.uncurry 𝔟) ∧
      (∃ lam Λ : ℝ, 0 < lam ∧ ∀ t x, lam ≤ 𝔟 t x ∧ 𝔟 t x ≤ Λ) ∧
      (∀ t x, IsSelfAdjoint (isoCoeff 𝔟 t x)) ∧
      (∃ lam : ℝ, 0 < lam ∧ ∀ t x (ξ : EuclideanSpace ℝ (Fin d)),
        lam * ‖ξ‖ ^ 2 ≤ ⟪isoCoeff 𝔟 t x ξ, ξ⟫_ℝ) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B < δ ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - ContinuousLinearMap.id ℝ _) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal A) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - isoCoeff 𝔟 s x) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal (B * |t - s| ^ (1 / 2 : ℝ))) ∧
      (∀ α : ℝ, 1 / 2 < α → α < 1 → ¬ ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - isoCoeff 𝔟 s x) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal (C * |t - s| ^ α)) ∧
      ContinuousOn F (Icc 0 1) ∧ MemLp F 2 (volume.restrict (Ioo 0 1)) ∧
      (∀ t, ∀ᵐ x ∂(volume.restrict Ω), (F t x).im = 0) ∧
      ContinuousOn U (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ofH10Ω d Ω (U s)) (U' t) (Icc 0 1) t) ∧
      ContinuousOn U' (Icc 0 1) ∧
      IntegrableOn (fun t => valΩ d Ω (U t)) (Ioo 0 1) ∧
      (∃ g : ℝ → L2Ω d Ω, IntegrableOn g (Ioo 0 1) ∧
        HasWeakDeriv (fun t => valΩ d Ω (U t)) g) ∧
      (∀ t, ∀ᵐ x ∂(volume.restrict Ω), (valΩ d Ω (U t) x).im = 0) ∧
      U 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : H10Ω d Ω,
        U' t w + formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (F t) w) ∧
      IsLionsSolutionΩ d Ω 𝔟 F U ∧
      (∀ W : ℝ → H10Ω d Ω, IsLionsSolutionΩ d Ω 𝔟 F W →
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), W t = U t) ∧
      (¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), U' t = ofL2Ω d Ω (g t)) ∧
      ¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), ∀ w : H10Ω d Ω,
          formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (g t) w

/-- **Corollary 1.2 for given parameters.**  Let `x₀ + rK ⊂ Ω`, `0 < r ≤ 1`, `0 < ε ≤ 1` and
`ε/480 + 2εC_β/r < δ`.  Then `𝔟(t,x) = 𝔞(r⁻²t, z₁)`, `F(t,x) = r⁻²G(r⁻²t, z)` and
`U(t,x) = W(r⁻²t, z)`, `z = r⁻¹(x - x₀)`, satisfy all clauses of Corollary 1.2. -/
theorem domainClauses_of_params (hχ : IsBumpFn χ) (h0 : χ ≠ 0)
    (hs : tsupport χ ⊆ {y | ∀ j, y j ∈ Ioo (-1 : ℝ) 1})
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω) {ε r : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ∀ z ∈ boxK n, x₀ + r • z ∈ Ω) {δ : ℝ} (hδ : ε / 480 + 2 * |ε| * Cβ D / r < δ) :
    ∃ U : ℝ → H10Ω (n + 1) Ω,
      (∀ t, valΩ (n + 1) Ω (U t)
        = pullL hr x₀ Ω (valΩ (n + 1) univ (uT D hχ ε (t / r ^ 2)))) ∧
      DomainClauses (n + 1) Ω δ (dB D ε r x₀) (pullT hr x₀ Ω (fT D hχ ε)) U
        (dualΩ (pullT hr x₀ Ω (fT D hχ ε))
          fun t => (r : ℂ)⁻¹ • pullL hr x₀ Ω (qT D hχ ε (t / r ^ 2))) := by
  have hW := isWeakSol_full D hχ hε.le hε1
  have hl := isLocalised_full D hχ hs ε
  have hG := not_memLp_pull hl hr hr1 x₀ hK hW.integrableOn (not_memLp_utT D hχ h0 hε)
  obtain ⟨U, hU, hval⟩ := hW.localise hl hr x₀ hΩ (isCompact_boxK n) hK
  refine ⟨U, hval, measurable_dB D x₀ ε r,
    ⟨479 / 480, 481 / 480, by norm_num, dB_bounds D x₀ hε.le hε1⟩,
    fun t x => isSelfAdjoint_smul_id _,
    ⟨479 / 480, by norm_num, fun t x ξ => ?_⟩,
    ⟨ε / 480, 2 * |ε| * Cβ D / r, by positivity,
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (Cβ_nonneg D)) hr.le, hδ,
      fun t _ => eLpNorm_isoCoeff_sub_id_le D x₀ Ω hε.le t,
      fun s _ t _ => eLpNorm_isoCoeff_sub_le D x₀ Ω ε hr s t⟩,
    fun α hα hα1 => not_holder_dB D x₀ hΩ hr hr1
      (fun z₁ hz₁ => hK _ (single_mem_boxK hz₁)) hε hα hα1,
    hU.continuous_F.continuousOn, memLp_of_continuousOn_Icc hU.continuous_F.continuousOn,
    im_pullT hr x₀ Ω (im_fT D hχ ε), hU.continuous_U.continuousOn,
    fun t ht => hU.hasDerivWithinAt ht, hU.continuous_dual.continuousOn,
    integrableOn_of_continuousOn_Icc hU.continuous_val.continuousOn,
    ⟨_, hU.integrableOn, hU.hasWeakDeriv⟩, fun t => ?_, hU.zero, fun t _ w => hU.equation t w,
    hU.isLionsSolutionΩ,
    fun W hW => isLionsSolutionΩ_unique hΩ (isBoundedCoeffΩ_dB D x₀ hε.le hε1)
      (fun t x => le_trans (by norm_num) (dB_bounds D x₀ hε.le hε1 t x).1) hW hU.isLionsSolutionΩ,
    hU.not_exists_L2_dual hΩ hG, hU.not_exists_L2_form hΩ hG⟩
  · rw [inner_isoCoeff]
    exact mul_le_mul_of_nonneg_right (dB_bounds D x₀ hε.le hε1 t x).1 (sq_nonneg _)
  · rw [hval]
    exact im_pullL hr x₀ Ω (im_uT D hχ ε _)

end LionsC12
