module

public import LionsC12.Construction.Defs
public import LionsC12.Coefficient.Blocks
public import LionsC12.Coefficient.Support
public import LionsC12.Coefficient.Holder
public import LionsC12.Modes.Trig
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Proposition 3.3: sharpness within the Hölder scale

The coefficient `𝔞 = 1 + ε β` is not `α`-Hölder continuous in time with values in `L^∞(0,π)` for
any `1/2 < α < 1`.  The proof is the paper's.

* The increments are tested against the Fourier coefficient
  `Λ_K(ζ) = (2/π) ∫₀^π ζ(x) cos(Kx) dx` (`fourierCoeff`), which satisfies
  `|Λ_K(ζ)| ≤ 2 ‖ζ‖_{L^∞(0,π)}` (`abs_fourierCoeff_le`).
* On the middle third `J_j` the cutoff is `1`, and spatial orthogonality removes every mode except
  the one that is tested: `Λ_{K_{j,m}}(𝔞(t) - 𝔞(s)) = ε K_{j,m}⁻¹ (sin θ_{j,m}(t) - sin θ_{j,m}(s))`
  for `s, t ∈ J_j` (`fourierCoeff_a_sub`).
* With `K = K_{j,1}`, `h_j = π/(2K²)` and `t_j = τ_j + n_j π/K²` such that `t_j, t_j + h_j ∈ J_j`
  (`exists_time_pair`) this gives `|Λ_K(𝔞(t_j + h_j) - 𝔞(t_j))| = ε/K`, hence
  `‖𝔞(t_j + h_j) - 𝔞(t_j)‖_{L^∞(0,π)} ≥ ε/(2K)` (`exists_increment_ge`).
* The `α`-Hölder quotient is at least `2^{α-1} π^{-α} ε K^{2α-1}` (`exists_holder_quotient_ge`),
  which is unbounded (`not_holder_Linfty`).

The paper takes `j` sufficiently large; for the frequencies of the construction every `j ≥ 1` will
do.
-/


@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Real
open scoped ENNReal

variable (D : Cutoffs)

/-! ### Arithmetic preliminaries -/

theorem K_one_nat (j : ℕ) : K j 1 = 256 * j * (j + 1) := by
  unfold K
  norm_num

theorem K_one_cast (j : ℕ) : (K j 1 : ℝ) = 256 * (j : ℝ) * ((j : ℝ) + 1) := by
  rw [K_one_nat]
  push_cast
  ring

/-- Any block index is dominated by its first frequency. -/
theorem le_K_one (j : ℕ) : (j : ℝ) ≤ (K j 1 : ℝ) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [K_one_cast]
  nlinarith [hj0]

/-- Choice of an integer multiple of `π / X` inside the middle third `[L/3, 2L/3]`, together with
a further half step `π / (2X)`.  This is the arithmetic core of the choice of `t_j` in the paper:
it only needs `9π ≤ 2 X L`, which for `X = K_{j,1}²` and `L = ℓ_j` holds with room to spare. -/
theorem exists_nat_step {X L : ℝ} (hX : 0 < X) (hL : 0 < L) (hXL : 9 * π ≤ 2 * X * L) :
    ∃ n : ℕ, L / 3 ≤ (n : ℝ) * π / X ∧ (n : ℝ) * π / X + π / (2 * X) ≤ 2 * L / 3 := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hden : (0 : ℝ) < 3 * π := by positivity
  have hXne : X ≠ 0 := ne_of_gt hX
  have hπne : π ≠ 0 := ne_of_gt hπ
  refine ⟨⌈X * L / (3 * π)⌉₊, ?_, ?_⟩
  · rw [le_div_iff₀ hX]
    have h := Nat.le_ceil (X * L / (3 * π))
    rw [div_le_iff₀ hden] at h
    linarith
  · have hX2 : (0 : ℝ) < 2 * X := by linarith
    refine le_of_mul_le_mul_right ?_ hX2
    have e1 : ((⌈X * L / (3 * π)⌉₊ : ℝ) * π / X + π / (2 * X)) * (2 * X)
        = 2 * (⌈X * L / (3 * π)⌉₊ : ℝ) * π + π := by
      field_simp
    rw [e1]
    have h : (⌈X * L / (3 * π)⌉₊ : ℝ) < X * L / (3 * π) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hX.le hL.le) hden.le)
    have h3 : (⌈X * L / (3 * π)⌉₊ : ℝ) * (3 * π) < (X * L / (3 * π) + 1) * (3 * π) :=
      mul_lt_mul_of_pos_right h hden
    have h4 : (X * L / (3 * π) + 1) * (3 * π) = X * L + 3 * π := by
      field_simp
    rw [h4] at h3
    linarith

theorem J_subset_Icc {j : ℕ} (hj : 1 ≤ j) : J j ⊆ Icc (0 : ℝ) 1 := fun _ hs => by
  have h := I_subset hj (J_subset_I hj hs)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### The Fourier coefficient `Λ_K` -/

/-- The Fourier coefficient `Λ_K(ζ) = (2/π) ∫₀^π ζ(x) cos(Kx) dx`. -/
def fourierCoeff (K : ℕ) (ζ : ℝ → ℝ) : ℝ := 2 / π * ∫ x in (0 : ℝ)..π, ζ x * cos (K * x)

/-- `|Λ_K(ζ)| ≤ 2 ‖ζ‖_{L^∞(0,π)}`. -/
theorem abs_fourierCoeff_le (K : ℕ) {ζ : ℝ → ℝ}
    (hm : AEStronglyMeasurable ζ (volume.restrict (Ioo 0 π)))
    (hζ : eLpNorm ζ ∞ (volume.restrict (Ioo 0 π)) ≠ ⊤) :
    |fourierCoeff K ζ| ≤ 2 * (eLpNorm ζ ∞ (volume.restrict (Ioo 0 π))).toReal := by
  set C := (eLpNorm ζ ∞ (volume.restrict (Ioo 0 π))).toReal with hC
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo 0 π)), |ζ x| ≤ C := by
    have h := ae_le_eLpNormEssSup (f := ζ) (μ := volume.restrict (Ioo 0 π))
    filter_upwards [h] with x hx
    rw [← eLpNorm_exponent_top hm] at hx
    have := ENNReal.toReal_mono hζ hx
    rwa [toReal_enorm, Real.norm_eq_abs] at this
  have hae' : ∀ᵐ x, x ∈ Set.uIoc 0 π → ‖ζ x * cos (K * x)‖ ≤ C := by
    rw [uIoc_of_le pi_pos.le]
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 hae
    filter_upwards [h1, Measure.ae_ne volume π] with x hx hxπ hmem
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxπ⟩)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae'
  rw [sub_zero, abs_of_pos pi_pos, Real.norm_eq_abs] at hI
  rw [fourierCoeff, abs_mul, abs_of_pos (div_pos two_pos pi_pos)]
  calc 2 / π * |∫ x in (0 : ℝ)..π, ζ x * cos (K * x)| ≤ 2 / π * (C * π) := by gcongr
    _ = 2 * C := by field_simp

/-- `Λ_K` of a finite cosine sum is its `K`-th coefficient, by orthogonality of the cosines on
`(0,π)`. -/
theorem fourierCoeff_sum_cos (s : Finset ℕ) (Kf : ℕ → ℕ) (b : ℕ → ℝ) {n : ℕ} (hn : n ∈ s)
    (hK : ∀ m ∈ s, Kf m ≠ 0) (hinj : ∀ m ∈ s, Kf m = Kf n → m = n) :
    fourierCoeff (Kf n) (fun x => ∑ m ∈ s, b m * cos (Kf m * x)) = b n := by
  have hterm : ∀ m ∈ s, (∫ x in (0 : ℝ)..π, b m * (cos (Kf m * x) * cos (Kf n * x)))
      = if m = n then b n * (π / 2) else 0 := by
    intro m hm
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos]
    by_cases hmn : m = n
    · subst hmn
      simp [hK m hm]
    · rw [ite_eq_right fun h => hmn (hinj m hm h), ite_eq_right hmn, mul_zero]
  have hsum : (∫ x in (0 : ℝ)..π, (∑ m ∈ s, b m * cos (Kf m * x)) * cos (Kf n * x))
      = b n * (π / 2) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun m _ => Continuous.intervalIntegrable
      (by fun_prop) _ _, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n, ite_eq_left hn]
  rw [fourierCoeff, hsum]
  field_simp

/-! ### The increments of the coefficient on `J_j` -/

/-- On the middle third of a block,
`𝔞(t,x) - 𝔞(s,x) = ∑_m ε K_{j,m}⁻¹ (sin θ_{j,m}(t) - sin θ_{j,m}(s)) cos(K_{j,m} x)`. -/
theorem a_sub_eq_sum_of_mem_J (ε : ℝ) {j : ℕ} (hj : 1 ≤ j) {s t : ℝ} (hs : s ∈ J j) (ht : t ∈ J j)
    (x : ℝ) :
    a D ε t x - a D ε s x = ∑ m ∈ Finset.Icc 1 (M j),
      ε * ((K j m : ℝ))⁻¹ * (sin (θ j m t) - sin (θ j m s)) * cos (K j m * x) := by
  rw [a, a, β_eq_block D (J_subset_I hj ht), β_eq_block D (J_subset_I hj hs), βblock, βblock,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [βmode, βmode, ηj_eq_one_of_mem_J D hj ht, ηj_eq_one_of_mem_J D hj hs]
  ring

/-- **Spatial orthogonality removes every mode except the tested one**: for `s, t ∈ J_j`,
`Λ_{K_{j,m}}(𝔞(t) - 𝔞(s)) = ε K_{j,m}⁻¹ (sin θ_{j,m}(t) - sin θ_{j,m}(s))`. -/
theorem fourierCoeff_a_sub (ε : ℝ) {j : ℕ} (hj : 1 ≤ j) {s t : ℝ} (hs : s ∈ J j) (ht : t ∈ J j)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (M j)) :
    fourierCoeff (K j m) (fun x => a D ε t x - a D ε s x)
      = ε * ((K j m : ℝ))⁻¹ * (sin (θ j m t) - sin (θ j m s)) := by
  rw [funext (a_sub_eq_sum_of_mem_J D ε hj hs ht)]
  exact fourierCoeff_sum_cos _ (K j)
    (fun m => ε * ((K j m : ℝ))⁻¹ * (sin (θ j m t) - sin (θ j m s))) hm
    (fun m _ => (K_pos hj).ne') fun m' _ h => K_injOn hj h

theorem aestronglyMeasurable_a_sub (ε t s : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x => a D ε t x - a D ε s x) μ :=
  ((continuous_a_x D ε t).sub (continuous_a_x D ε s)).aestronglyMeasurable

theorem eLpNorm_a_sub_ne_top (ε t s : ℝ) :
    eLpNorm (fun x => a D ε t x - a D ε s x) ∞ (volume.restrict (Ioo 0 π)) ≠ ⊤ := by
  have hb : ∀ r x, |a D ε r x| ≤ 1 + |ε| * (1 / 480) := fun r x => by
    rw [a]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    gcongr
    exact abs_β_le D r x
  rw [eLpNorm_exponent_top (aestronglyMeasurable_a_sub D ε t s _)]
  refine (eLpNormEssSup_lt_top_of_ae_bound (C := 2 * (1 + |ε| * (1 / 480)))
    (Filter.Eventually.of_forall fun x => ?_)).ne
  rw [Real.norm_eq_abs]
  linarith [abs_sub (a D ε t x) (a D ε s x), hb t x, hb s x]

/-- For `s, t ∈ J_j` and every mode of the block,
`ε K_{j,m}⁻¹ |sin θ_{j,m}(t) - sin θ_{j,m}(s)| ≤ 2 ‖𝔞(t) - 𝔞(s)‖_{L^∞(0,π)}`. -/
theorem mul_abs_sin_sub_le_eLpNorm {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) {s t : ℝ}
    (hs : s ∈ J j) (ht : t ∈ J j) {m : ℕ} (hm : m ∈ Finset.Icc 1 (M j)) :
    ε * ((K j m : ℝ))⁻¹ * |sin (θ j m t) - sin (θ j m s)| ≤
      2 * (eLpNorm (fun x => a D ε t x - a D ε s x) ∞ (volume.restrict (Ioo 0 π))).toReal := by
  have h := abs_fourierCoeff_le (K j m) (aestronglyMeasurable_a_sub D ε t s _)
    (eLpNorm_a_sub_ne_top D ε t s)
  rwa [fourierCoeff_a_sub D ε hj hs ht hm, abs_mul, abs_of_nonneg (by positivity)] at h

/-! ### The choice of the times and the lower bound -/

/-- The times `t_j = τ_j + n_j π/K²` and `t_j + h_j`, `h_j = π/(2K²)`, `K = K_{j,1}`, both in the
middle third `J_j`; between them `sin θ_{j,1}` changes by `±1`. -/
theorem exists_time_pair {j : ℕ} (hj : 1 ≤ j) :
    ∃ t h : ℝ, 0 < h ∧ h = π / (2 * (K j 1 : ℝ) ^ 2) ∧ t ∈ J j ∧ t + h ∈ J j ∧
      |sin (θ j 1 (t + h)) - sin (θ j 1 t)| = 1 := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hπ4 : π ≤ 4 := Real.pi_le_four
  have hx512 : (512 : ℝ) ≤ (K j 1 : ℝ) := by exact_mod_cast K_ge hj le_rfl
  have hx0 : (0 : ℝ) < (K j 1 : ℝ) := by linarith
  have hxsq : (0 : ℝ) < (K j 1 : ℝ) ^ 2 := pow_pos hx0 2
  have hxℓ : (K j 1 : ℝ) * ℓ j = 16 := by simpa using K_mul_ℓ (j := j) (m := 1) hj
  have hℓx2 : (K j 1 : ℝ) ^ 2 * ℓ j = 16 * (K j 1 : ℝ) := by
    linear_combination (K j 1 : ℝ) * hxℓ
  obtain ⟨n, hn1, hn2⟩ :=
    exists_nat_step (X := (K j 1 : ℝ) ^ 2) (L := ℓ j) hxsq (ℓ_pos hj) (by linarith)
  have hh : (0 : ℝ) < π / (2 * (K j 1 : ℝ) ^ 2) := by positivity
  refine ⟨τ j + n * π / (K j 1 : ℝ) ^ 2, π / (2 * (K j 1 : ℝ) ^ 2), hh, rfl,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have hθ1 : θ j 1 (τ j + n * π / (K j 1 : ℝ) ^ 2) = n * π := by
    rw [θ]; field_simp; ring
  have hθ2 : θ j 1 (τ j + n * π / (K j 1 : ℝ) ^ 2 + π / (2 * (K j 1 : ℝ) ^ 2))
      = n * π + π / 2 := by
    rw [θ]; field_simp; ring
  rw [hθ1, hθ2, Real.sin_nat_mul_pi, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, sub_zero,
    abs_neg_one_pow]

/-- For every `j ≥ 1` there are `t_j, t_j + h_j ∈ J_j`, `h_j = π/(2K²)`, `K = K_{j,1}`, with
`‖𝔞(t_j + h_j) - 𝔞(t_j)‖_{L^∞(0,π)} ≥ ε/(2K)`. -/
theorem exists_increment_ge {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) :
    ∃ t h : ℝ, 0 < h ∧ h = π / (2 * (K j 1 : ℝ) ^ 2) ∧ t ∈ J j ∧ t + h ∈ J j ∧
      ε / (2 * (K j 1 : ℝ)) ≤
        (eLpNorm (fun x => a D ε (t + h) x - a D ε t x) ∞ (volume.restrict (Ioo 0 π))).toReal := by
  obtain ⟨t, h, hh, hheq, ht, hth, hsin⟩ := exists_time_pair hj
  refine ⟨t, h, hh, hheq, ht, hth, ?_⟩
  have h1 := mul_abs_sin_sub_le_eLpNorm D hε hj ht hth
    (m := 1) (Finset.mem_Icc.2 ⟨le_rfl, hj⟩)
  rw [hsin, mul_one] at h1
  have hK : (0 : ℝ) < K j 1 := by exact_mod_cast K_pos hj
  have e : ε / (2 * (K j 1 : ℝ)) = ε * ((K j 1 : ℝ))⁻¹ / 2 := by field_simp
  rw [e]
  linarith

/-! ### Proposition 3.3 -/

/-- **The `α`-Hölder quotient.**  For every `j ≥ 1` there are `t_j, t_j + h_j ∈ J_j`, `h_j > 0`, with
`‖𝔞(t_j + h_j) - 𝔞(t_j)‖_{L^∞(0,π)} / h_j^α ≥ 2^{α-1} π^{-α} ε K_{j,1}^{2α-1}`. -/
theorem exists_holder_quotient_ge {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ t h : ℝ, 0 < h ∧ t ∈ J j ∧ t + h ∈ J j ∧
      2 ^ (α - 1) * π ^ (-α) * ε * (K j 1 : ℝ) ^ (2 * α - 1) ≤
        (eLpNorm (fun x => a D ε (t + h) x - a D ε t x) ∞ (volume.restrict (Ioo 0 π))).toReal
          / h ^ α := by
  obtain ⟨t, h, hh, hheq, ht, hth, hge⟩ := exists_increment_ge D hε hj
  refine ⟨t, h, hh, ht, hth, ?_⟩
  have hK : (0 : ℝ) < K j 1 := by exact_mod_cast K_pos hj
  have hπ := pi_pos
  rw [le_div_iff₀ (rpow_pos_of_pos hh α)]
  refine le_trans (le_of_eq ?_) hge
  have e1 : h ^ α = π ^ α * (2 ^ α * (K j 1 : ℝ) ^ (2 * α))⁻¹ := by
    rw [hheq, div_rpow hπ.le (by positivity), mul_rpow two_pos.le (by positivity),
      ← rpow_natCast (K j 1 : ℝ) 2, ← rpow_mul hK.le, div_eq_mul_inv]
    norm_num
  have hπα : π ^ α ≠ 0 := (rpow_pos_of_pos hπ α).ne'
  have h2α : (2 : ℝ) ^ α ≠ 0 := (rpow_pos_of_pos two_pos α).ne'
  have hKα : (K j 1 : ℝ) ^ (2 * α) ≠ 0 := (rpow_pos_of_pos hK _).ne'
  rw [e1, rpow_sub two_pos, rpow_one, rpow_neg hπ.le, rpow_sub hK, rpow_one]
  field_simp

/-- **Proposition 3.3**: for `1/2 < α < 1`, `𝔞 ∉ C^{0,α}([0,1];L^∞(0,π))`; no constant bounds the
`α`-Hölder quotients on `[0,1]`. -/
theorem not_holder {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : 1 / 2 < α) (_hα1 : α < 1) (C : ℝ) :
    ∃ s t : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧ s ≠ t ∧
      C * |t - s| ^ α <
        (eLpNorm (fun x => a D ε t x - a D ε s x) ∞ (volume.restrict (Ioo 0 π))).toReal := by
  have hc : 0 < 2 ^ (α - 1) * π ^ (-α) * ε := by
    have := pi_pos; positivity
  -- `K_{j,1}^{2α-1} → ∞`
  have hlim : Filter.Tendsto (fun j : ℕ => 2 ^ (α - 1) * π ^ (-α) * ε *
      (K j 1 : ℝ) ^ (2 * α - 1)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp (Filter.tendsto_atTop_mono le_K_one
      tendsto_natCast_atTop_atTop)).const_mul_atTop hc
  obtain ⟨j, hjC, hj⟩ :=
    ((hlim.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨t, h, hh, ht, hth, hq⟩ := exists_holder_quotient_ge D hε.le α hj
  refine ⟨t, t + h, J_subset_Icc hj ht, J_subset_Icc hj hth, by linarith, ?_⟩
  rw [add_sub_cancel_left, abs_of_pos hh, ← lt_div_iff₀ (rpow_pos_of_pos hh α)]
  exact hjC.trans_le hq

/-- **Proposition 3.3**, in the form of the statement of Theorem 1.1. -/
theorem not_holder_Linfty {ε : ℝ} (hε : 0 < ε) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    ¬ ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (fun x => a D ε t x - a D ε s x) ∞ (volume.restrict (Ioo 0 π))
        ≤ ENNReal.ofReal (C * |t - s| ^ α) := by
  rintro ⟨C, hC⟩
  obtain ⟨s, t, hs, ht, -, hlt⟩ := not_holder D hε hα hα1 (max C 0)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC s hs t ht)
  rw [ENNReal.toReal_ofReal'] at h
  have hr : 0 ≤ |t - s| ^ α := rpow_nonneg (abs_nonneg _) α
  have h2 : max (C * |t - s| ^ α) 0 ≤ max C 0 * |t - s| ^ α :=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) (mul_nonneg (le_max_right _ _) hr)
  exact absurd (h.trans h2) (not_le.2 hlt)

end LionsC12

end
