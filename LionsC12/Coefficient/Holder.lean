module

public import LionsC12.Construction.Defs
public import LionsC12.Coefficient.Blocks
public import LionsC12.Coefficient.Support
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Proposition 3.2: ellipticity and `1/2`-Hölder time regularity of the coefficient

This file contains the proof of Proposition 3.2 of the paper: the coefficient
`𝔞 = 1 + ε β` is bounded, uniformly close to `1`, and `1/2`-Hölder continuous in
time, uniformly in `x`.

The heart of the matter is the lacunary sum estimate `lacunary_min_sum_le`, the origin of the
exponent `1/2`: for the frequencies `K_m = 16^m K₀` and `h > 0`,
`∑_m min (2 / K_m) (K_m h) ≤ (16/15) h^{1/2} + (32/15) h^{1/2}`.
As in the paper the sum is split at `K_h = h^{-1/2}`, and the two parts are bounded by the geometric
sums `h ∑_{K_m ≤ K_h} K_m ≤ (16/15) h K_h` (`sum_le_of_le_split`) and
`2 ∑_{K_m > K_h} K_m⁻¹ ≤ (32/15) K_h⁻¹` (`sum_inv_le_of_split_lt`).
-/


@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ### Uniform bounds on `β` and `𝔞` -/

/-- The `0`-th block is trivial (the mode index set `Icc 1 (M 0)` is empty). -/
private lemma βblock_zero (t x : ℝ) : βblock D 0 t x = 0 := by
  have hemp : Finset.Icc 1 (M 0) = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by simp [M])
  unfold βblock
  rw [hemp, Finset.sum_empty]

theorem abs_β_le (t x : ℝ) : |β D t x| ≤ 1 / 480 := by
  by_cases hex : ∃ j, t ∈ I j
  · obtain ⟨j, ht⟩ := hex
    have hj1 : 1 ≤ j := one_le_of_mem_I ht
    rw [β_eq_block D ht x]
    have h1 := abs_βblock_le D hj1 t x
    have h2 := S_le hj1
    have h3 := ℓ_le hj1
    linarith
  · simp only [not_exists] at hex
    rw [β_eq_zero D hex x]
    rw [abs_zero]
    norm_num

theorem a_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (t x : ℝ) : 479 / 480 ≤ a D ε t x := by
  have hb := abs_le.mp (abs_β_le D t x)
  unfold a
  nlinarith [hb.1, hb.2, hε0, hε]

theorem a_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (t x : ℝ) : a D ε t x ≤ 481 / 480 := by
  have hb := abs_le.mp (abs_β_le D t x)
  unfold a
  nlinarith [hb.1, hb.2, hε0, hε]

theorem abs_a_sub_one_le {ε : ℝ} (hε0 : 0 ≤ ε) (t x : ℝ) : |a D ε t x - 1| ≤ ε / 480 := by
  have he : a D ε t x - 1 = ε * β D t x := by unfold a; ring
  rw [he, abs_mul, abs_of_nonneg hε0]
  have h := mul_le_mul_of_nonneg_left (abs_β_le D t x) hε0
  linarith

/-! ### The lacunary sum estimate -/

/-- The finite geometric sum with ratio `16`: `∑_{m=1}^{N} 16^m ≤ (16/15) 16^N`. -/
theorem sum_Icc_pow_le (N : ℕ) : ∑ m ∈ Finset.Icc 1 N, (16 : ℝ) ^ m ≤ 16 / 15 * 16 ^ N := by
  suffices h : ∑ m ∈ Finset.Icc 1 N, (16 : ℝ) ^ m = 16 / 15 * 16 ^ N - 16 / 15 by rw [h]; linarith
  induction N with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring

/-- The geometric tail with ratio `1/16`: `∑_{m=n}^{N} 16^{-m} ≤ (16/15) 16^{-n}`. -/
theorem sum_Icc_inv_pow_le {n N : ℕ} (hnN : n ≤ N) :
    ∑ m ∈ Finset.Icc n N, ((16 : ℝ) ^ m)⁻¹ ≤ 16 / 15 * ((16 : ℝ) ^ n)⁻¹ := by
  suffices h : ∑ m ∈ Finset.Icc n N, ((16 : ℝ) ^ m)⁻¹
      = 16 / 15 * ((16 : ℝ) ^ n)⁻¹ - 1 / 15 * ((16 : ℝ) ^ N)⁻¹ by
    have : (0 : ℝ) ≤ ((16 : ℝ) ^ N)⁻¹ := by positivity
    rw [h]; linarith
  induction N, hnN using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]; ring
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ, mul_inv]
    ring

/-- The low frequencies: `∑_{K_m ≤ X} K_m ≤ (16/15) X` for `K_m = 16^m K₀`. -/
theorem sum_le_of_le_split {K₀ X : ℝ} (hK₀ : 0 < K₀) (hX : 0 < X) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => (16 : ℝ) ^ m * K₀ ≤ X), (16 : ℝ) ^ m * K₀
      ≤ 16 / 15 * X := by
  set s := (Finset.Icc 1 N).filter (fun m => (16 : ℝ) ^ m * K₀ ≤ X) with hs
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  · -- the largest index `n` with `K_n ≤ X`
    have hn := Finset.mem_filter.1 (s.max'_mem hne)
    set n := s.max' hne
    have hsub : s ⊆ Finset.Icc 1 n := fun m hm =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1, s.le_max' m hm⟩
    calc ∑ m ∈ s, (16 : ℝ) ^ m * K₀ ≤ ∑ m ∈ Finset.Icc 1 n, (16 : ℝ) ^ m * K₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ m ∈ Finset.Icc 1 n, (16 : ℝ) ^ m) * K₀ := (Finset.sum_mul _ _ _).symm
      _ ≤ 16 / 15 * 16 ^ n * K₀ := by gcongr; exact sum_Icc_pow_le n
      _ = 16 / 15 * (16 ^ n * K₀) := by ring
      _ ≤ 16 / 15 * X := by gcongr; exact hn.2

/-- The high frequencies: `∑_{K_m > X} K_m⁻¹ ≤ (16/15) X⁻¹` for `K_m = 16^m K₀`. -/
theorem sum_inv_le_of_split_lt {K₀ X : ℝ} (hK₀ : 0 < K₀) (hX : 0 < X) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ (16 : ℝ) ^ m * K₀ ≤ X), ((16 : ℝ) ^ m * K₀)⁻¹
      ≤ 16 / 15 * X⁻¹ := by
  set s := (Finset.Icc 1 N).filter (fun m => ¬ (16 : ℝ) ^ m * K₀ ≤ X) with hs
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  · -- the smallest index `n` with `K_n > X`
    have hn := Finset.mem_filter.1 (s.min'_mem hne)
    set n := s.min' hne
    have hsub : s ⊆ Finset.Icc n N := fun m hm =>
      Finset.mem_Icc.2 ⟨s.min'_le m hm, (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2⟩
    calc ∑ m ∈ s, ((16 : ℝ) ^ m * K₀)⁻¹ ≤ ∑ m ∈ Finset.Icc n N, ((16 : ℝ) ^ m * K₀)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ m ∈ Finset.Icc n N, ((16 : ℝ) ^ m)⁻¹) * K₀⁻¹ := by
          simp_rw [mul_inv]; exact (Finset.sum_mul _ _ _).symm
      _ ≤ 16 / 15 * ((16 : ℝ) ^ n)⁻¹ * K₀⁻¹ := by
          gcongr; exact sum_Icc_inv_pow_le (Finset.mem_Icc.1 hn.1).2
      _ = 16 / 15 * ((16 : ℝ) ^ n * K₀)⁻¹ := by rw [mul_inv]; ring
      _ ≤ 16 / 15 * X⁻¹ := by gcongr; exact (not_le.1 hn.2).le

/-- **The lacunary sum estimate**: for `K_m = 16^m K₀`, `K₀ > 0`, and `h ≥ 0`,
`∑_{m=1}^{N} min (2/K_m) (K_m h) ≤ (16/15 + 32/15) h^{1/2}`, by splitting at `K_h = h^{-1/2}`. -/
theorem lacunary_min_sum_le (K₀ : ℝ) (hK₀ : 0 < K₀) (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, min (2 / (16 ^ m * K₀)) (16 ^ m * K₀ * h)
      ≤ (16 / 15 + 32 / 15) * Real.sqrt h := by
  rcases hh.eq_or_lt with rfl | hpos
  · -- the case `h = 0`
    refine (Finset.sum_nonpos fun m _ => (min_le_right _ _).trans ?_).trans (by simp)
    rw [mul_zero]
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hpos
  have hhs : h * (Real.sqrt h)⁻¹ = Real.sqrt h := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  -- `K_h = h^{-1/2}`
  have hKh : 0 < (Real.sqrt h)⁻¹ := inv_pos.2 hs
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun m => (16 : ℝ) ^ m * K₀ ≤ (Real.sqrt h)⁻¹),
    add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => (16 : ℝ) ^ m * K₀ ≤ (Real.sqrt h)⁻¹),
            (16 : ℝ) ^ m * K₀ * h := Finset.sum_le_sum fun m _ => min_le_right _ _
      _ = (∑ m ∈ (Finset.Icc 1 N).filter (fun m => (16 : ℝ) ^ m * K₀ ≤ (Real.sqrt h)⁻¹),
            (16 : ℝ) ^ m * K₀) * h := (Finset.sum_mul _ _ _).symm
      _ ≤ 16 / 15 * (Real.sqrt h)⁻¹ * h := by
          gcongr; exact sum_le_of_le_split hK₀ hKh N
      _ = 16 / 15 * Real.sqrt h := by rw [mul_assoc, mul_comm _ h, hhs]
  · calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ (16 : ℝ) ^ m * K₀ ≤ (Real.sqrt h)⁻¹),
            2 * ((16 : ℝ) ^ m * K₀)⁻¹ := Finset.sum_le_sum fun m _ => by
          rw [← div_eq_mul_inv]; exact min_le_left _ _
      _ = 2 * ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ (16 : ℝ) ^ m * K₀ ≤ (Real.sqrt h)⁻¹),
            ((16 : ℝ) ^ m * K₀)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (16 / 15 * ((Real.sqrt h)⁻¹)⁻¹) := by
          gcongr; exact sum_inv_le_of_split_lt hK₀ hKh N
      _ = 32 / 15 * Real.sqrt h := by rw [inv_inv]; ring

/-! ### The `1/2`-Hölder estimate -/

/-- The Hölder constant of one block: `C_η/15` from the cutoff, `16/15 + 32/15` from the two parts of
the lacunary sum, and `2/15` from the increments longer than the block. -/
def Cβ : ℝ := D.Cη / 15 + (16 / 15 + 32 / 15) + 2 / 15

theorem Cβ_nonneg : 0 ≤ Cβ D := by
  have := D.Cη_nonneg
  unfold Cβ
  linarith

/-- One mode of the difference: a Lipschitz part coming from the cutoff plus the oscillatory
part `min (2 K⁻¹) (K h)`. -/
theorem abs_βmode_sub_le {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (s t x : ℝ) :
    |βmode D j m t x - βmode D j m s x|
      ≤ D.Cη / ℓ j * |t - s| * ((K j m : ℝ))⁻¹
        + min (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹)) ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|) := by
  have hℓ : 0 < ℓ j := ℓ_pos hj
  have hℓ0 : ℓ j ≠ 0 := ne_of_gt hℓ
  have hK : (0 : ℝ) < (K j m : ℝ) := Nat.cast_pos.mpr (K_pos hj)
  have hK0 : (K j m : ℝ) ≠ 0 := ne_of_gt hK
  have hKi : (0 : ℝ) ≤ ((K j m : ℝ))⁻¹ := inv_nonneg.mpr hK.le
  have hKe : (K j m : ℝ) = (16 : ℝ) ^ m * (ℓ j)⁻¹ := by
    have hKℓ : (K j m : ℝ) * ℓ j = (16 : ℝ) ^ m := K_mul_ℓ (j := j) (m := m) hj
    rw [← hKℓ, mul_assoc, mul_inv_cancel₀ hℓ0, mul_one]
  -- the two pieces
  have hdecomp : βmode D j m t x - βmode D j m s x
      = (ηj D j t - ηj D j s) *
          (((K j m : ℝ))⁻¹ * sin (θ j m t) * cos ((K j m : ℝ) * x))
        + (ηj D j s * ((K j m : ℝ))⁻¹ * cos ((K j m : ℝ) * x)) *
            (sin (θ j m t) - sin (θ j m s)) := by
    unfold βmode
    ring
  have hbound1 : |((K j m : ℝ))⁻¹ * sin (θ j m t) * cos ((K j m : ℝ) * x)| ≤ ((K j m : ℝ))⁻¹ := by
    have e : |((K j m : ℝ))⁻¹ * sin (θ j m t) * cos ((K j m : ℝ) * x)|
        = ((K j m : ℝ))⁻¹ * |sin (θ j m t)| * |cos ((K j m : ℝ) * x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hKi]
    rw [e]
    have h1 : ((K j m : ℝ))⁻¹ * |sin (θ j m t)| ≤ ((K j m : ℝ))⁻¹ :=
      mul_le_of_le_one_right hKi (Real.abs_sin_le_one _)
    have h2 : ((K j m : ℝ))⁻¹ * |sin (θ j m t)| * |cos ((K j m : ℝ) * x)|
        ≤ ((K j m : ℝ))⁻¹ * |sin (θ j m t)| :=
      mul_le_of_le_one_right (mul_nonneg hKi (abs_nonneg _)) (Real.abs_cos_le_one _)
    linarith
  have hbound2 : |ηj D j s * ((K j m : ℝ))⁻¹ * cos ((K j m : ℝ) * x)| ≤ ((K j m : ℝ))⁻¹ := by
    have e : |ηj D j s * ((K j m : ℝ))⁻¹ * cos ((K j m : ℝ) * x)|
        = |ηj D j s| * ((K j m : ℝ))⁻¹ * |cos ((K j m : ℝ) * x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hKi]
    rw [e]
    have h1 : |ηj D j s| * ((K j m : ℝ))⁻¹ ≤ ((K j m : ℝ))⁻¹ :=
      mul_le_of_le_one_left hKi (abs_ηj_le_one D j s)
    have h2 : |ηj D j s| * ((K j m : ℝ))⁻¹ * |cos ((K j m : ℝ) * x)|
        ≤ |ηj D j s| * ((K j m : ℝ))⁻¹ :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hKi) (Real.abs_cos_le_one _)
    linarith
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul (abs_ηj_sub_le D hj s t) hbound1 (abs_nonneg _) ?_
    exact mul_nonneg (div_nonneg D.Cη_nonneg hℓ.le) (abs_nonneg _)
  · rw [abs_mul]
    rcases le_total (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹))
        ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|) with hcase | hcase
    · rw [min_eq_left hcase]
      have hsin : |sin (θ j m t) - sin (θ j m s)| ≤ 2 := by
        calc |sin (θ j m t) - sin (θ j m s)| ≤ |sin (θ j m t)| + |sin (θ j m s)| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc |ηj D j s * ((K j m : ℝ))⁻¹ * cos ((K j m : ℝ) * x)| *
              |sin (θ j m t) - sin (θ j m s)|
          ≤ ((K j m : ℝ))⁻¹ * 2 := mul_le_mul hbound2 hsin (abs_nonneg _) hKi
        _ = 2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹) := by rw [← hKe]; ring
    · rw [min_eq_right hcase]
      have hθ : θ j m t - θ j m s = (K j m : ℝ) ^ 2 * (t - s) := by
        unfold θ; ring
      have hsin : |sin (θ j m t) - sin (θ j m s)| ≤ (K j m : ℝ) ^ 2 * |t - s| := by
        have e : |θ j m t - θ j m s| = (K j m : ℝ) ^ 2 * |t - s| := by
          rw [hθ, abs_mul, abs_of_nonneg (sq_nonneg ((K j m : ℝ)))]
        exact (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq e)
      calc |ηj D j s * ((K j m : ℝ))⁻¹ * cos ((K j m : ℝ) * x)| *
              |sin (θ j m t) - sin (θ j m s)|
          ≤ ((K j m : ℝ))⁻¹ * ((K j m : ℝ) ^ 2 * |t - s|) :=
            mul_le_mul hbound2 hsin (abs_nonneg _) hKi
        _ = (((K j m : ℝ))⁻¹ * (K j m : ℝ)) * ((K j m : ℝ) * |t - s|) := by ring
        _ = (K j m : ℝ) * |t - s| := by rw [inv_mul_cancel₀ hK0, one_mul]
        _ = (16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s| := by rw [hKe]

theorem abs_βblock_sub_le {j : ℕ} (hj : 1 ≤ j) (s t x : ℝ) :
    |βblock D j t x - βblock D j s x| ≤ Cβ D * Real.sqrt |t - s| := by
  have hCη := D.Cη_nonneg
  have hℓ : 0 < ℓ j := ℓ_pos hj
  have hℓ0 : ℓ j ≠ 0 := ne_of_gt hℓ
  have hℓ1 : ℓ j ≤ 1 := ℓ_le_one hj
  have hh : (0:ℝ) ≤ |t - s| := abs_nonneg _
  have hsq : (0:ℝ) ≤ Real.sqrt |t - s| := Real.sqrt_nonneg _
  rcases le_total (ℓ j) |t - s| with hcase | hcase
  · -- long time increments: use the uniform bound on each block
    have h1 : |βblock D j t x| ≤ S j := abs_βblock_le D hj t x
    have h2 : |βblock D j s x| ≤ S j := abs_βblock_le D hj s x
    have h3 : S j ≤ ℓ j / 15 := S_le hj
    have h4 : ℓ j ≤ Real.sqrt |t - s| := by
      have h5 : ℓ j ≤ Real.sqrt (ℓ j) := by
        rw [Real.le_sqrt hℓ.le hℓ.le]
        nlinarith [mul_nonneg hℓ.le (by linarith : (0:ℝ) ≤ 1 - ℓ j)]
      exact h5.trans (Real.sqrt_le_sqrt hcase)
    calc |βblock D j t x - βblock D j s x| ≤ |βblock D j t x| + |βblock D j s x| :=
          abs_sub _ _
      _ ≤ 2 * (ℓ j / 15) := by linarith
      _ ≤ 2 / 15 * Real.sqrt |t - s| := by linarith
      _ ≤ Cβ D * Real.sqrt |t - s| :=
          mul_le_mul_of_nonneg_right (by unfold Cβ; linarith) hsq
  · -- short time increments: the modewise estimate
    have hK₀ : (0:ℝ) < (ℓ j)⁻¹ := inv_pos.mpr hℓ
    have hsub : |t - s| ≤ Real.sqrt |t - s| := by
      rw [Real.le_sqrt hh hh]
      nlinarith [mul_nonneg hh (by linarith : (0:ℝ) ≤ 1 - |t - s|)]
    have hsum : |βblock D j t x - βblock D j s x|
        ≤ ∑ m ∈ Finset.Icc 1 (M j), (D.Cη / ℓ j * |t - s| * ((K j m : ℝ))⁻¹
            + min (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹)) ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|)) := by
      have e : βblock D j t x - βblock D j s x
          = ∑ m ∈ Finset.Icc 1 (M j), (βmode D j m t x - βmode D j m s x) := by
        unfold βblock
        exact (Finset.sum_sub_distrib _ _).symm
      rw [e]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => abs_βmode_sub_le D hj m s t x)
    have hsplit : ∑ m ∈ Finset.Icc 1 (M j), (D.Cη / ℓ j * |t - s| * ((K j m : ℝ))⁻¹
          + min (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹)) ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|))
        = D.Cη / ℓ j * |t - s| * (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹)
          + ∑ m ∈ Finset.Icc 1 (M j),
              min (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹)) ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hS : (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹) ≤ ℓ j / 15 := S_le hj
    have hfirst : D.Cη / ℓ j * |t - s| * (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹)
        ≤ D.Cη / 15 * Real.sqrt |t - s| := by
      have hpos : (0:ℝ) ≤ D.Cη / ℓ j * |t - s| :=
        mul_nonneg (div_nonneg hCη hℓ.le) hh
      have h1 : D.Cη / ℓ j * |t - s| * (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹)
          ≤ D.Cη / ℓ j * |t - s| * (ℓ j / 15) := mul_le_mul_of_nonneg_left hS hpos
      have h2 : D.Cη / ℓ j * |t - s| * (ℓ j / 15) = D.Cη / 15 * |t - s| := by
        have hl : ℓ j / ℓ j = 1 := div_self hℓ0
        calc D.Cη / ℓ j * |t - s| * (ℓ j / 15)
            = (ℓ j / ℓ j) * (D.Cη / 15 * |t - s|) := by ring
          _ = D.Cη / 15 * |t - s| := by rw [hl, one_mul]
      have h3 : D.Cη / 15 * |t - s| ≤ D.Cη / 15 * Real.sqrt |t - s| :=
        mul_le_mul_of_nonneg_left hsub (by linarith)
      linarith
    have hsecond : ∑ m ∈ Finset.Icc 1 (M j),
        min (2 / ((16 : ℝ) ^ m * (ℓ j)⁻¹)) ((16 : ℝ) ^ m * (ℓ j)⁻¹ * |t - s|)
          ≤ (16 / 15 + 32 / 15) * Real.sqrt |t - s| :=
      lacunary_min_sum_le ((ℓ j)⁻¹) hK₀ (|t - s|) hh (M j)
    have hCβ : Cβ D * Real.sqrt |t - s|
        = D.Cη / 15 * Real.sqrt |t - s| + (16 / 15 + 32 / 15) * Real.sqrt |t - s|
          + 2 / 15 * Real.sqrt |t - s| := by
      unfold Cβ; ring
    have hlast : (0:ℝ) ≤ 2 / 15 * Real.sqrt |t - s| := by linarith
    rw [hsplit] at hsum
    rw [hCβ]
    linarith

/-- The one-block estimate, also for the (trivial) block `j = 0`. -/
private lemma abs_βblock_sub_le' (j : ℕ) (s t x : ℝ) :
    |βblock D j t x - βblock D j s x| ≤ Cβ D * Real.sqrt |t - s| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [βblock_zero D t x, βblock_zero D s x, sub_zero, abs_zero]
    exact mul_nonneg (Cβ_nonneg D) (Real.sqrt_nonneg _)
  · exact abs_βblock_sub_le D hj s t x

/-- At each time, `β` is given by a single block, and all other blocks vanish. -/
private lemma exists_index (t x : ℝ) :
    ∃ j, β D t x = βblock D j t x ∧ ∀ i, i ≠ j → βblock D i t x = 0 := by
  by_cases hex : ∃ j, t ∈ I j
  · obtain ⟨j, ht⟩ := hex
    exact ⟨j, β_eq_block D ht x, fun i hij => βblock_eq_zero D (notMem_I_of_mem_I ht hij) x⟩
  · simp only [not_exists] at hex
    refine ⟨0, ?_, fun i _ => βblock_eq_zero D (hex i) x⟩
    rw [β_eq_zero D hex x, βblock_zero D t x]

theorem abs_β_sub_le (s t x : ℝ) : |β D t x - β D s x| ≤ 2 * Cβ D * Real.sqrt |t - s| := by
  obtain ⟨j, hjβ, hjz⟩ := exists_index D t x
  obtain ⟨k, hkβ, hkz⟩ := exists_index D s x
  by_cases hjk : j = k
  · subst hjk
    rw [hjβ, hkβ]
    have h1 := abs_βblock_sub_le' D j s t x
    have h2 : (0:ℝ) ≤ Cβ D * Real.sqrt |t - s| :=
      mul_nonneg (Cβ_nonneg D) (Real.sqrt_nonneg _)
    linarith
  · have h1 : βblock D k t x = 0 := hjz k (Ne.symm hjk)
    have h2 : βblock D j s x = 0 := hkz j hjk
    have hdiff : β D t x - β D s x
        = (βblock D j t x - βblock D j s x) + (βblock D k t x - βblock D k s x) := by
      rw [hjβ, hkβ, h1, h2]; ring
    rw [hdiff]
    calc |(βblock D j t x - βblock D j s x) + (βblock D k t x - βblock D k s x)|
        ≤ |βblock D j t x - βblock D j s x| + |βblock D k t x - βblock D k s x| :=
          abs_add_le _ _
      _ ≤ Cβ D * Real.sqrt |t - s| + Cβ D * Real.sqrt |t - s| :=
          add_le_add (abs_βblock_sub_le' D j s t x) (abs_βblock_sub_le' D k s t x)
      _ = 2 * Cβ D * Real.sqrt |t - s| := by ring

theorem abs_a_sub_le (ε : ℝ) (s t x : ℝ) :
    |a D ε t x - a D ε s x| ≤ 2 * |ε| * Cβ D * Real.sqrt |t - s| := by
  have hdiff : a D ε t x - a D ε s x = ε * (β D t x - β D s x) := by
    unfold a; ring
  rw [hdiff, abs_mul]
  calc |ε| * |β D t x - β D s x| ≤ |ε| * (2 * Cβ D * Real.sqrt |t - s|) :=
        mul_le_mul_of_nonneg_left (abs_β_sub_le D s t x) (abs_nonneg _)
    _ = 2 * |ε| * Cβ D * Real.sqrt |t - s| := by ring

end LionsC12

end
