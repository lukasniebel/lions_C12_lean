module

public import LionsC12.Construction.Defs

/-!
# The zero extension of a function on `(0,π)`

`Z g` is the extension by zero of `g : (0,π) → ℝ` to `ℝ` (`E₀` in the paper), as an explicit
function.  It is continuous if `g` is continuous with `g(0) = g(π) = 0` (`continuous_Z`).  The zero
extension on `L²` and on `H¹₀` is in `LionsC12.Transfer.ZeroExtension`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open Real

/-- The zero extension of a function on `(0,π)` to the whole line. -/
def Z (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ Set.Ioo (0 : ℝ) π then g x else 0

theorem Z_of_mem {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) π) : Z g x = g x := ite_eq_left hx

theorem Z_of_notMem {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) π) : Z g x = 0 := ite_eq_right hx

theorem abs_Z_le (g : ℝ → ℝ) (x : ℝ) : |Z g x| ≤ |g x| := by
  unfold Z
  split_ifs with h
  · exact le_refl _
  · simp

theorem Z_eventuallyEq_of_mem {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) π) :
    Z g =ᶠ[nhds x] g := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact Z_of_mem hy

private theorem lt_zero_or_pi_lt {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) π) (hx0 : x ≠ 0) (hxπ : x ≠ π) :
    x < 0 ∨ π < x := by
  rcases lt_or_ge x 0 with h | h
  · exact Or.inl h
  · have hx0' : 0 < x := lt_of_le_of_ne h (Ne.symm hx0)
    have hnot : ¬ x < π := fun hlt => hx ⟨hx0', hlt⟩
    exact Or.inr (lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hxπ))

theorem Z_eventuallyEq_zero {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) π) (hx0 : x ≠ 0)
    (hxπ : x ≠ π) : Z g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
  rcases lt_zero_or_pi_lt hx hx0 hxπ with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    exact Z_of_notMem (fun hy' => absurd hy'.1 (not_lt.2 (le_of_lt hy)))
  · filter_upwards [Ioi_mem_nhds h] with y hy
    exact Z_of_notMem (fun hy' => absurd hy'.2 (not_lt.2 (le_of_lt hy)))

/-- The zero extension of a continuous function vanishing at `0` and `π` is continuous. -/
theorem continuous_Z {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (hπ : g π = 0) :
    Continuous (Z g) := by
  have key : ∀ x₀ : ℝ, g x₀ = 0 → ContinuousAt (Z g) x₀ := by
    intro x₀ hx₀
    have hz : Z g x₀ = 0 := by
      unfold Z; split_ifs with h
      · exact hx₀
      · rfl
    rw [ContinuousAt, hz]
    refine squeeze_zero_norm (a := fun y => ‖g y‖) (fun y => ?_) ?_
    · simpa [Real.norm_eq_abs] using abs_Z_le g y
    · have h := (hg.norm).tendsto x₀
      simpa [hx₀] using h
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hmem : x ∈ Set.Ioo (0 : ℝ) π
  · exact hg.continuousAt.congr (Z_eventuallyEq_of_mem hmem).symm
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact key 0 h0
    · rcases eq_or_ne x π with rfl | hxπ
      · exact key π hπ
      · exact continuousAt_const.congr (Z_eventuallyEq_zero hmem hx0 hxπ).symm

end LionsC12

end
