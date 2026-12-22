module

public import LionsC12.Coefficient.Holder
public import LionsC12.Forcing.Continuity
public import LionsC12.Forcing.Elliptic
public import LionsC12.Solution.L1

/-!
# The bound of the coefficient and the time support of the construction

* every block lies in `(1/8, 7/8)`, so `ρ'` and `∂ₜu` vanish outside that interval
  (`notMem_I_of_time`, `ρ'_eq_zero_of_time`, `ut_eq_zero_of_time`);
* `|𝔞| ≤ 481/480` for `0 ≤ ε ≤ 1` (`abs_a_le`).
-/

@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ## The time support -/

/-- All blocks live inside `(1/8, 7/8)`. -/
theorem notMem_I_of_time {t : ℝ} (ht : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) (j : ℕ) : t ∉ I j := by
  intro hmem
  have hj : 1 ≤ j := one_le_of_mem_I hmem
  have h := I_subset hj hmem
  exact ht ⟨by linarith [h.1], by linarith [h.2]⟩

theorem ρ'_eq_zero_of_time {t : ℝ} (ht : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) : D.ρ' t = 0 := by
  by_contra h; exact ht (D.ρ'_supp t h)

theorem ut_eq_zero_of_time (ε : ℝ) {t : ℝ} (ht : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) (x : ℝ) :
    ut D ε t x = 0 := by
  rw [ut, ρ'_eq_zero_of_time D ht, vt_eq_zero D ε (notMem_I_of_time ht) x]
  ring

/-! ## The bound of the coefficient -/

theorem abs_a_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t x : ℝ) : |a D ε t x| ≤ 481 / 480 := by
  have h1 := a_ge D hε0 hε1 t x
  have h2 := a_le D hε0 hε1 t x
  rw [abs_le]; constructor <;> linarith

end LionsC12
