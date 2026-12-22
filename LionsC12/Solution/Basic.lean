module

public import LionsC12.Construction.Defs
public import LionsC12.Coefficient.Blocks
public import LionsC12.Coefficient.Support
public import LionsC12.Modes.Trig
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.Order.Group

/-!
# Section 4: the candidate solution, its derivatives, and the ODE (4.2)

This file contains the differential calculus for the candidate solution
`u = ρ φ + v`:

* the derivative of the phase `θ_{j,m}` and of the mode amplitudes `y_{j,m}`,
* the ODE (4.2) `y' + K² y = -ε η_j sin θ + r`,
* the pointwise bounds on `y`, `r`, `y'`,
* all spatial derivatives (blockwise and globally),
* the boundary values of `∂ₓu`,
* formula (4.6) for `∂_t u` on the middle third `J_j`.
-/


@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ## Elementary trigonometric bounds -/

private lemma abs_sin_sub_cos_le (z : ℝ) : |sin z - cos z| ≤ 2 := by
  have h1 := neg_one_le_sin z
  have h2 := sin_le_one z
  have h3 := neg_one_le_cos z
  have h4 := cos_le_one z
  rw [abs_le]
  constructor <;> linarith

private lemma abs_cos_add_sin_le (z : ℝ) : |cos z + sin z| ≤ 2 := by
  have h1 := neg_one_le_sin z
  have h2 := sin_le_one z
  have h3 := neg_one_le_cos z
  have h4 := cos_le_one z
  rw [abs_le]
  constructor <;> linarith

/-! ## The phase and the mode amplitudes -/

theorem hasDerivAt_θ (j m : ℕ) (t : ℝ) : HasDerivAt (θ j m) ((K j m : ℝ) ^ 2) t := by
  have h : HasDerivAt (fun s : ℝ => (K j m : ℝ) ^ 2 * (s - τ j)) ((K j m : ℝ) ^ 2 * 1) t :=
    HasDerivAt.const_mul _ ((hasDerivAt_id' t).sub_const (τ j))
  rw [mul_one] at h
  exact h

theorem hasDerivAt_y (ε : ℝ) (j m : ℕ) (t : ℝ) :
    HasDerivAt (y D ε j m) (y' D ε j m t) t := by
  have hθ : HasDerivAt (θ j m) ((K j m : ℝ) ^ 2) t := hasDerivAt_θ j m t
  have hsc : HasDerivAt (fun s => sin (θ j m s) - cos (θ j m s))
      (cos (θ j m t) * (K j m : ℝ) ^ 2 - -sin (θ j m t) * (K j m : ℝ) ^ 2) t :=
    HasDerivAt.fun_sub hθ.sin hθ.cos
  have hη : HasDerivAt (ηj D j) (ηj' D j t) t := hasDerivAt_ηj D j t
  have key := HasDerivAt.fun_mul (hη.const_mul (-(ε / (2 * (K j m : ℝ) ^ 2)))) hsc
  refine key.congr_deriv ?_
  simp only [y']
  ring

/-- Equation (4.2). -/
theorem y_ode (ε : ℝ) (j m : ℕ) (t : ℝ) :
    y' D ε j m t + (K j m : ℝ) ^ 2 * y D ε j m t
      = -ε * ηj D j t * sin (θ j m t) + r D ε j m t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [y, y', r, ηj_zero_block, ηj'_zero_block]
  · have hKpos : (0 : ℝ) < (K j m : ℝ) := by exact_mod_cast K_pos hj
    have hk2 : ((K j m : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hKpos)
    simp only [y, y', r]
    field_simp
    try ring

/-! ## Bounds on `y`, `r`, `y'` -/

private lemma abs_y_le_abs (ε : ℝ) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (t : ℝ) :
    |y D ε j m t| ≤ |ε| / (K j m : ℝ) ^ 2 := by
  have hKpos : (0 : ℝ) < (K j m : ℝ) := by exact_mod_cast K_pos hj
  have hk2 : (0 : ℝ) < ((K j m : ℝ)) ^ 2 := pow_pos hKpos 2
  have hk2' : ((K j m : ℝ)) ^ 2 ≠ 0 := ne_of_gt hk2
  have hc : (0 : ℝ) ≤ |ε| / (2 * (K j m : ℝ) ^ 2) := by positivity
  have h1 : |ηj D j t| ≤ 1 := abs_ηj_le_one D j t
  calc |y D ε j m t|
      = |ε| / (2 * (K j m : ℝ) ^ 2) * |ηj D j t| * |sin (θ j m t) - cos (θ j m t)| := by
        rw [y, abs_mul, abs_mul, abs_neg, abs_div,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 * (K j m : ℝ) ^ 2 by positivity)]
    _ ≤ |ε| / (2 * (K j m : ℝ) ^ 2) * 1 * 2 := by
        refine mul_le_mul ?_ (abs_sin_sub_cos_le _) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hc
    _ = |ε| / (K j m : ℝ) ^ 2 := by
        field_simp

theorem abs_y_le {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (t : ℝ) :
    |y D ε j m t| ≤ ε / (K j m : ℝ) ^ 2 := by
  have h := abs_y_le_abs D ε hj m t
  rwa [abs_of_nonneg hε] at h

theorem abs_r_le {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (t : ℝ) :
    |r D ε j m t| ≤ ε * D.Cη / ((K j m : ℝ) ^ 2 * ℓ j) := by
  have hKpos : (0 : ℝ) < (K j m : ℝ) := by exact_mod_cast K_pos hj
  have hk2 : (0 : ℝ) < ((K j m : ℝ)) ^ 2 := pow_pos hKpos 2
  have hk2' : ((K j m : ℝ)) ^ 2 ≠ 0 := ne_of_gt hk2
  have hℓ : 0 < ℓ j := ℓ_pos hj
  have hℓ' : ℓ j ≠ 0 := ne_of_gt hℓ
  have hc : (0 : ℝ) ≤ ε / (2 * (K j m : ℝ) ^ 2) := div_nonneg hε (by positivity)
  have hCη : (0 : ℝ) ≤ D.Cη / ℓ j := div_nonneg D.Cη_nonneg hℓ.le
  have h1 : |ηj' D j t| ≤ D.Cη / ℓ j := abs_ηj'_le D hj t
  calc |r D ε j m t|
      = ε / (2 * (K j m : ℝ) ^ 2) * |ηj' D j t| * |sin (θ j m t) - cos (θ j m t)| := by
        rw [r, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
    _ ≤ ε / (2 * (K j m : ℝ) ^ 2) * (D.Cη / ℓ j) * 2 := by
        refine mul_le_mul ?_ (abs_sin_sub_cos_le _) (abs_nonneg _) (mul_nonneg hc hCη)
        exact mul_le_mul_of_nonneg_left h1 hc
    _ = ε * D.Cη / ((K j m : ℝ) ^ 2 * ℓ j) := by
        field_simp

theorem abs_y'_le {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) (t : ℝ) :
    |y' D ε j m t| ≤ ε * (D.Cη + 1) := by
  have hKpos : (0 : ℝ) < (K j m : ℝ) := by exact_mod_cast K_pos hj
  have hk2 : (0 : ℝ) < ((K j m : ℝ)) ^ 2 := pow_pos hKpos 2
  have hk2' : ((K j m : ℝ)) ^ 2 ≠ 0 := ne_of_gt hk2
  have hℓ : 0 < ℓ j := ℓ_pos hj
  have hℓ' : ℓ j ≠ 0 := ne_of_gt hℓ
  have hkl : 1 ≤ (K j m : ℝ) ^ 2 * ℓ j := one_le_K_sq_mul_ℓ hj
  have hc : (0 : ℝ) ≤ ε / (2 * (K j m : ℝ) ^ 2) := div_nonneg hε (by positivity)
  have h1 : |ηj' D j t| ≤ D.Cη / ℓ j := abs_ηj'_le D hj t
  have h2 : |ηj D j t| ≤ 1 := abs_ηj_le_one D j t
  have hA : |ηj' D j t * (sin (θ j m t) - cos (θ j m t))| ≤ D.Cη / ℓ j * 2 := by
    rw [abs_mul]
    exact mul_le_mul h1 (abs_sin_sub_cos_le _) (abs_nonneg _) (div_nonneg D.Cη_nonneg hℓ.le)
  have hB : |ηj D j t * (K j m : ℝ) ^ 2 * (cos (θ j m t) + sin (θ j m t))|
      ≤ (K j m : ℝ) ^ 2 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk2.le]
    have h3 : |ηj D j t| * (K j m : ℝ) ^ 2 ≤ 1 * (K j m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hk2.le
    calc |ηj D j t| * (K j m : ℝ) ^ 2 * |cos (θ j m t) + sin (θ j m t)|
        ≤ 1 * (K j m : ℝ) ^ 2 * 2 :=
          mul_le_mul h3 (abs_cos_add_sin_le _) (abs_nonneg _) (by positivity)
      _ = (K j m : ℝ) ^ 2 * 2 := by ring
  have hsum : |y' D ε j m t|
      ≤ ε / (2 * (K j m : ℝ) ^ 2) * (D.Cη / ℓ j * 2 + (K j m : ℝ) ^ 2 * 2) := by
    rw [y', abs_mul, abs_neg, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hB)) hc
  refine hsum.trans ?_
  have hdiv : D.Cη / ((K j m : ℝ) ^ 2 * ℓ j) ≤ D.Cη := div_le_self D.Cη_nonneg hkl
  have hexp : ε / (2 * (K j m : ℝ) ^ 2) * (D.Cη / ℓ j * 2 + (K j m : ℝ) ^ 2 * 2)
      = ε * (D.Cη / ((K j m : ℝ) ^ 2 * ℓ j)) + ε := by
    field_simp
  rw [hexp]
  have h4 : ε * (D.Cη / ((K j m : ℝ) ^ 2 * ℓ j)) ≤ ε * D.Cη :=
    mul_le_mul_of_nonneg_left hdiv hε
  nlinarith

/-! ## Spatial derivatives -/

theorem hasDerivAt_βblock_x (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun x => βblock D j t x) (βxblock D j t x) x := by
  simp only [βblock, βxblock]
  refine HasDerivAt.fun_sum (fun m hm => ?_)
  simp only [Finset.mem_Icc, M] at hm
  have hj : 1 ≤ j := le_trans hm.1 hm.2
  have hKR : ((K j m : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (K_pos hj).ne'
  have hcos : HasDerivAt (fun x : ℝ => cos ((K j m : ℝ) * x))
      (-sin ((K j m : ℝ) * x) * ((K j m : ℝ) * 1)) x :=
    (HasDerivAt.const_mul ((K j m : ℝ)) (hasDerivAt_id' x)).cos
  have h := hcos.const_mul (ηj D j t * ((K j m : ℝ))⁻¹ * sin (θ j m t))
  show HasDerivAt (fun x => βmode D j m t x) _ x
  refine h.congr_deriv ?_
  field_simp

theorem hasDerivAt_β_x (t x : ℝ) : HasDerivAt (fun x => β D t x) (βx D t x) x := by
  obtain ⟨j, hj⟩ := exists_block t
  by_cases ht : t ∈ I j
  · exact ((hasDerivAt_βblock_x D j t x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => β_eq_block D ht s)).congr_deriv
        (βx_eq_block D ht x).symm
  · have hall : ∀ i, t ∉ I i := by
      intro i
      by_cases hij : i = j
      · subst hij; exact ht
      · exact hj i hij
    exact (((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => β_eq_zero D hall s)).congr_deriv
        (βx_eq_zero D hall x).symm)

theorem hasDerivAt_a_x (ε : ℝ) (t x : ℝ) :
    HasDerivAt (fun x => a D ε t x) (ε * βx D t x) x := by
  simp only [a]
  exact ((hasDerivAt_β_x D t x).const_mul ε).const_add 1

theorem hasDerivAt_vblock_x (ε : ℝ) (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun x => vblock D ε j t x) (vxblock D ε j t x) x := by
  simp only [vblock, vxblock]
  exact HasDerivAt.fun_sum (fun m _ => (hasDerivAt_p (K j m) x).const_mul (y D ε j m t))

theorem hasDerivAt_vxblock_x (ε : ℝ) (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun x => vxblock D ε j t x) (vxxblock D ε j t x) x := by
  simp only [vxblock, vxxblock]
  exact HasDerivAt.fun_sum (fun m _ => (hasDerivAt_p' (K j m) x).const_mul (y D ε j m t))

theorem hasDerivAt_v_x (ε : ℝ) (t x : ℝ) : HasDerivAt (fun x => v D ε t x) (vx D ε t x) x := by
  obtain ⟨j, hj⟩ := exists_block t
  by_cases ht : t ∈ I j
  · exact ((hasDerivAt_vblock_x D ε j t x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => v_eq_block D ε ht s)).congr_deriv
        (vx_eq_block D ε ht x).symm
  · have hall : ∀ i, t ∉ I i := by
      intro i
      by_cases hij : i = j
      · subst hij; exact ht
      · exact hj i hij
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => v_eq_zero D ε hall s)).congr_deriv
        (vx_eq_zero D ε hall x).symm

theorem hasDerivAt_vx_x (ε : ℝ) (t x : ℝ) : HasDerivAt (fun x => vx D ε t x) (vxx D ε t x) x := by
  obtain ⟨j, hj⟩ := exists_block t
  by_cases ht : t ∈ I j
  · exact ((hasDerivAt_vxblock_x D ε j t x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => vx_eq_block D ε ht s)).congr_deriv
        (vxx_eq_block D ε ht x).symm
  · have hall : ∀ i, t ∉ I i := by
      intro i
      by_cases hij : i = j
      · subst hij; exact ht
      · exact hj i hij
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => vx_eq_zero D ε hall s)).congr_deriv
        (vxx_eq_zero D ε hall x).symm

theorem hasDerivAt_u_x (ε : ℝ) (t x : ℝ) : HasDerivAt (fun x => u D ε t x) (ux D ε t x) x := by
  simp only [u, ux]
  exact HasDerivAt.fun_add ((hasDerivAt_φ x).const_mul (D.ρ t)) (hasDerivAt_v_x D ε t x)

theorem continuous_u_x (ε t : ℝ) : Continuous (u D ε t) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_u_x D ε t x).continuousAt

theorem hasDerivAt_ux_x (ε : ℝ) (t x : ℝ) : HasDerivAt (fun x => ux D ε t x) (uxx D ε t x) x := by
  simp only [ux, uxx]
  exact HasDerivAt.fun_add ((hasDerivAt_φ' x).const_mul (D.ρ t)) (hasDerivAt_vx_x D ε t x)

/-- The flux `𝔞 ∂_x u` has spatial derivative `-𝒜u`. -/
theorem hasDerivAt_flux (ε : ℝ) (t x : ℝ) :
    HasDerivAt (fun x => a D ε t x * ux D ε t x) (-(Au D ε t x)) x := by
  have h := HasDerivAt.fun_mul (hasDerivAt_a_x D ε t x) (hasDerivAt_ux_x D ε t x)
  refine h.congr_deriv ?_
  simp only [Au]
  ring

/-! ## Boundary values -/

theorem ux_zero_left (ε t : ℝ) : ux D ε t 0 = 0 := by
  have hv : vx D ε t 0 = 0 := by
    rw [vx]
    exact finsum_eq_zero_of_forall_eq_zero fun j => by simp [vxblock, p'_zero]
  simp [ux, hv, φ'_zero]

theorem ux_zero_right (ε t : ℝ) : ux D ε t π = 0 := by
  have hv : vx D ε t π = 0 := by
    rw [vx]
    exact finsum_eq_zero_of_forall_eq_zero fun j => by simp [vxblock, p'_pi]
  simp [ux, hv, φ'_pi]

/-! ## Formula (4.6) on the middle third -/

theorem ut_on_J (ε : ℝ) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ J j) (x : ℝ) :
    ut D ε t x
      = ∑ m ∈ Finset.Icc 1 (M j), (-(ε / 2) * (cos (θ j m t) + sin (θ j m t))) * p (K j m) x := by
  have htI : t ∈ I j := J_subset_I hj ht
  rw [ut, ρ'_eq_zero_of_mem_I D htI, zero_mul, zero_add, vt_eq_block D ε htI x, vtblock]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hKpos : (0 : ℝ) < (K j m : ℝ) := by exact_mod_cast K_pos hj
  have hk2 : ((K j m : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hKpos)
  rw [y', ηj'_eq_zero_of_mem_J D hj ht, ηj_eq_one_of_mem_J D hj ht]
  field_simp
  try ring

end LionsC12

end
