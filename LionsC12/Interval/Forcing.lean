module

public import LionsC12.Interval.Solution

/-!
# Proposition 5.1 in the paper's spaces: `f ∈ C([0,1];H)`

The forcing `f = f₀ + R + ε L_β v` as a curve in `H = L²((0,π);ℂ)` (`fH`), and the equation:

* `fH_eq` — `f = f₀ + ∑_j R_j + ∑_j ε L_{β_j}v_j` in `H`;
* `norm_RH_le`, `norm_LH_le` — `‖R_j‖_{C(ℝ;H)} ≤ Cε ℓ_j` and
  `‖ε L_{β_j}v_j‖_{C(ℝ;H)} ≤ Cε² M_j S_j ≤ Cε²/(j+1)`;
* `continuous_fH` — **Proposition 5.1**: the blocks have disjoint supports and their suprema tend
  to `0`, so both series converge uniformly in `H` and `f ∈ C(ℝ;H)`;
* `form_uV` — `u(t) ∈ D(A_H(t))` for every `t`: the sum defining `v(t)` is finite, `φ` and the
  modes `p_K` belong to `D₀`, and `D₀ ⊆ D(A_H(t))` by Proposition 3.4;
* `equation_uV` — `u'(t) + 𝒜(t)u(t) = f(t)` in `V'` for every `t`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate

variable (D : Cutoffs)

/-! ### The blocks of the forcing -/

/-- The forcing `f(t) ∈ H`. -/
def fH (ε t : ℝ) : L2 Iπ := toL2c (f D ε t) (continuous_f_x D ε t)

theorem im_fH (ε t : ℝ) : ∀ᵐ x ∂(volume.restrict (Ioo 0 π)), (fH D ε t x).im = 0 :=
  im_toL2c _

/-- `f₀(t) = ρ'(t)φ + ρ(t)A_{0,H}φ ∈ H`. -/
def f0H (t : ℝ) : L2 Iπ :=
  D.ρ' t • toL2c φ continuous_φ + D.ρ t • toL2c (fun x => -φ'' x) continuous_φ''.neg

theorem continuous_f0H : Continuous (f0H D) :=
  (D.ρ'_continuous.smul continuous_const).add ((continuous_ρ D).smul continuous_const)

theorem continuous_Rblock_x (ε : ℝ) (j : ℕ) (t : ℝ) : Continuous fun x => Rblock D ε j t x :=
  Continuous.uncurry_left (f := Rblock D ε j) t (continuous_Rblock D ε j)

theorem continuous_εLβvblock (ε : ℝ) (j : ℕ) :
    Continuous fun q : ℝ × ℝ => ε * Lβvblock D ε j q.1 q.2 :=
  continuous_const.mul (continuous_Lβvblock D ε j)

theorem continuous_εLβvblock_x (ε : ℝ) (j : ℕ) (t : ℝ) :
    Continuous fun x => ε * Lβvblock D ε j t x :=
  Continuous.uncurry_left (f := fun t x => ε * Lβvblock D ε j t x) t (continuous_εLβvblock D ε j)

/-- The block `R_j(t) = ∑_m E_{j,m}(t) ∈ H`. -/
def RH (ε : ℝ) (j : ℕ) (t : ℝ) : L2 Iπ := toL2c (Rblock D ε j t) (continuous_Rblock_x D ε j t)

/-- The block `ε L_{β_j(t,·)}v_j(t) ∈ H`. -/
def LH (ε : ℝ) (j : ℕ) (t : ℝ) : L2 Iπ :=
  toL2c (fun x => ε * Lβvblock D ε j t x) (continuous_εLβvblock_x D ε j t)

theorem continuous_RH (ε : ℝ) (j : ℕ) : Continuous (RH D ε j) :=
  continuous_toL2c_of_joint (continuous_Rblock D ε j)

theorem continuous_LH (ε : ℝ) (j : ℕ) : Continuous (LH D ε j) :=
  continuous_toL2c_of_joint (g := fun t x => ε * Lβvblock D ε j t x) (continuous_εLβvblock D ε j)

theorem RH_eq_zero (ε : ℝ) {j : ℕ} {t : ℝ} (h : ηj D j t = 0) (h' : ηj' D j t = 0) :
    RH D ε j t = 0 := by
  rw [RH, toL2c_congr _ continuous_const fun x _ => Rblock_eq_zero_of_ηj D ε h h' x, toL2c_zero]

theorem LH_eq_zero (ε : ℝ) {j : ℕ} {t : ℝ} (h : ηj D j t = 0) : LH D ε j t = 0 := by
  rw [LH, toL2c_congr _ continuous_const fun x _ => ?_, toL2c_zero]
  rw [Lβvblock, βxblock_eq_zero_of_ηj D h, βblock_eq_zero_of_ηj D h]
  ring

/-- `‖R_j(t)‖_H ≤ Cε ℓ_j`. -/
theorem norm_RH_le {ε : ℝ} (hε0 : 0 ≤ ε) (j : ℕ) (t : ℝ) :
    ‖RH D ε j t‖ ≤ 2 * (ε * (D.Cη + 1) * ℓ j) := by
  refine norm_toL2c_le_of_abs_le _ fun x => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Rblock, M, ℓ]
  · exact abs_Rblock_le_ℓ D hε0 hj t x

/-- `‖ε L_{β_j(t,·)}v_j(t)‖_H ≤ Cε² M_j S_j ≤ Cε²/(j+1)`. -/
theorem norm_LH_le {ε : ℝ} (hε0 : 0 ≤ ε) (j : ℕ) (t : ℝ) :
    ‖LH D ε j t‖ ≤ 2 * (ε * (ε / (60 * ((j : ℝ) + 1)))) := by
  refine norm_toL2c_le_of_abs_le _ fun x => ?_
  rw [abs_mul, abs_of_nonneg hε0]
  exact mul_le_mul_of_nonneg_left (abs_Lβvblock_le D hε0 j t x) hε0

/-- The decomposition `f = f₀ + ∑_j R_j + ∑_j ε L_{β_j}v_j` in `H`. -/
theorem fH_eq (ε t : ℝ) :
    fH D ε t = f0H D t + ∑' j, RH D ε j t + ∑' j, LH D ε j t := by
  obtain ⟨j, hj⟩ := exists_active_block D t
  have hη : ∀ i, i ≠ j → ηj D i t = 0 := fun i hi => (hj i hi).1
  rw [tsum_eq_single j fun i hi => RH_eq_zero D ε (hj i hi).1 (hj i hi).2,
    tsum_eq_single j fun i hi => LH_eq_zero D ε (hη i hi), f0H, RH, LH, fH,
    ← toL2c_real_smul, ← toL2c_real_smul, ← toL2c_add, ← toL2c_add, ← toL2c_add]
  refine toL2c_congr _ _ fun x _ => ?_
  rw [f, f0, Lβv, Lβvblock, R_eq_block' D ε hj, β_eq_block' D hη, βx_eq_block' D hη,
    vx_eq_block' D ε hη, vxx_eq_block' D ε hη]
  ring

/-- **Proposition 5.1**: `f ∈ C(ℝ;H)`.  The blocks `R_j` and `ε L_{β_j}v_j` have disjoint
supports, and `‖R_j‖_{C(ℝ;H)} ≤ Cε ℓ_j → 0`, `‖ε L_{β_j}v_j‖_{C(ℝ;H)} ≤ Cε²/(j+1) → 0`, so both
series converge uniformly in `H`. -/
theorem continuous_fH {ε : ℝ} (hε0 : 0 ≤ ε) : Continuous (fH D ε) := by
  have hR : Continuous fun t => ∑' j, RH D ε j t := by
    refine continuous_tsum_of_disjoint (continuous_RH D ε) (norm_RH_le D hε0) ?_ fun t => ?_
    · simpa using (summable_ℓ.tendsto_atTop_zero.const_mul (ε * (D.Cη + 1))).const_mul 2
    · obtain ⟨j, hj⟩ := exists_active_block D t
      exact ⟨j, fun i hi => RH_eq_zero D ε (hj i hi).1 (hj i hi).2⟩
  have hL : Continuous fun t => ∑' j, LH D ε j t := by
    refine continuous_tsum_of_disjoint (continuous_LH D ε) (norm_LH_le D hε0) ?_ fun t => ?_
    · have h : Tendsto (fun j : ℕ => 2 * (ε * (ε / 60 * (1 / ((j : ℝ) + 1))))) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (ε / 60)).const_mul ε |>.const_mul 2
      refine h.congr fun j => ?_
      field_simp
    · obtain ⟨j, hj⟩ := exists_active_block D t
      exact ⟨j, fun i hi => LH_eq_zero D ε (hj i hi).1⟩
  exact (((continuous_f0H D).add hR).add hL).congr fun t => (fH_eq D ε t).symm

/-! ### `u(t) ∈ D(A_H(t))` -/

/-- `𝒜(t)u(t) = -∂ₓ(𝔞(t,·)∂ₓu(t)) ∈ H`. -/
def AuH (ε t : ℝ) : L2 Iπ := toL2c (Au D ε t) (continuous_Au_x D ε t)

/-- `u(t) ∈ D₀`: `u(t)` is a finite linear combination of `φ` and the modes `p_K`, which belong
to `D₀`. -/
theorem isRealisation_one_uV (ε t : ℝ) :
    IsRealisation one 0 (uV D ε t)
      (toL2c (fun x => -uxx D ε t x) (continuous_uxx_x D ε t).neg) := by
  obtain ⟨j, hj⟩ := exists_active_block D t
  have h := (isRealisation_one_φV.real_smul_one (D.ρ t)).add_one
    (IsRealisation.sum_one (Finset.Icc 1 (M j)) fun m => (isRealisation_pV (K j m)).real_smul_one
      (y D ε j m t))
  rw [uV, tsum_eq_single j fun i hi => vV_eq_zero D ε (hj i hi).1, vV]
  convert h using 1
  rw [← toL2c_real_smul, ← toL2c_sum, ← toL2c_add]
  refine toL2c_congr _ _ fun x _ => ?_
  rw [uxx, vxx_eq_block' D ε fun i hi => (hj i hi).1, vxxblock]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- **`u(t) ∈ D(A_H(t))` for every `t`**, by `u(t) ∈ D₀` and Proposition 3.4
(`isRealisation_a_of_one`), with `A_H(t)u(t) = 𝔞 A_{0,H}u(t) - ∂ₓ𝔞 ∂ₓu(t) = -∂ₓ(𝔞 ∂ₓu)(t)`. -/
theorem isRealisation_uV (ε t : ℝ) : IsRealisation (a D ε) t (uV D ε t) (AuH D ε t) := by
  have h := isRealisation_a_of_one D ε t (isRealisation_one_uV D ε t)
  convert h using 1
  rw [dx_uV, mulL2_toL2c, mulL2_toL2c, ← toL2c_sub]
  refine toL2c_congr _ _ fun x _ => ?_
  rw [Au]
  ring

theorem form_uV (ε t : ℝ) (w : H10 Iπ) :
    form Iπ (a D ε) t (uV D ε t) w = ofL2 Iπ (AuH D ε t) w := isRealisation_uV D ε t w

/-! ### The equation -/

theorem utH_add_AuH (ε t : ℝ) : utH D ε t + AuH D ε t = fH D ε t := by
  rw [utH, AuH, fH, ← toL2c_add]
  exact toL2c_congr _ _ fun x _ => pde D ε t x

/-- The equation `u'(t) + 𝒜(t)u(t) = f(t)` in `V'`, for every `t`. -/
theorem equation_uV (ε t : ℝ) (w : H10 Iπ) :
    uV' D ε t w + form Iπ (a D ε) t (uV D ε t) w = ofL2 Iπ (fH D ε t) w := by
  rw [form_uV, uV', ← utH_add_AuH D ε t, ofL2_add']
  rfl

end LionsC12
