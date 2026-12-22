module

public import LionsC12.Construction.Defs
public import LionsC12.Coefficient.Blocks
public import LionsC12.Coefficient.Support
public import LionsC12.Modes.Trig
public import LionsC12.Solution.Basic
public import LionsC12.Forcing.Cancellation

/-!
# The elliptic part `𝒜(t)u(t)` at a fixed time

For every fixed time `t` the functions `∂ₓβ`, `∂ₓu`, `∂ₓ²u`, `∂ₜu`, `f` and
`𝒜(t)u(t) = -∂ₓ(𝔞(t,·) ∂ₓu(t))` are continuous in `x`, hence they represent elements of
`H = L²(0,π)`; `mem_block_or_not` is the dichotomy that at each time at most one block is active.
-/


@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ### Block dichotomy -/

/-- Either `t` lies in some block `I_j`, or it lies in none. -/
theorem mem_block_or_not (t : ℝ) : (∃ j, t ∈ I j) ∨ (∀ i, t ∉ I i) := by
  by_cases h : ∃ j, t ∈ I j
  · exact Or.inl h
  · exact Or.inr fun i hi => h ⟨i, hi⟩

/-! ### Continuity in the space variable -/

theorem continuous_βxblock_x (j : ℕ) (t : ℝ) : Continuous fun x => βxblock D j t x := by
  show Continuous fun x : ℝ =>
    ∑ m ∈ Finset.Icc 1 (M j), -(ηj D j t * sin (θ j m t) * sin (K j m * x))
  exact continuous_finsetSum _ fun m _ =>
    (continuous_const.mul (continuous_sin_mul ((K j m : ℕ) : ℝ))).neg

theorem continuous_vxxblock_x (ε : ℝ) (j : ℕ) (t : ℝ) :
    Continuous fun x => vxxblock D ε j t x := by
  show Continuous fun x : ℝ => ∑ m ∈ Finset.Icc 1 (M j), y D ε j m t * p'' (K j m) x
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_p'' (K j m))

theorem continuous_vtblock_x (ε : ℝ) (j : ℕ) (t : ℝ) :
    Continuous fun x => vtblock D ε j t x := by
  show Continuous fun x : ℝ => ∑ m ∈ Finset.Icc 1 (M j), y' D ε j m t * p (K j m) x
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_p (K j m))

theorem continuous_βx_x (t : ℝ) : Continuous fun x => βx D t x := by
  rcases mem_block_or_not t with ⟨j, hj⟩ | h
  · have e : (fun x => βx D t x) = fun x => βxblock D j t x :=
      funext fun x => βx_eq_block D hj x
    rw [e]; exact continuous_βxblock_x D j t
  · have e : (fun x => βx D t x) = fun _ => (0 : ℝ) := funext fun x => βx_eq_zero D h x
    rw [e]; exact continuous_const

theorem continuous_vxx_x (ε t : ℝ) : Continuous fun x => vxx D ε t x := by
  rcases mem_block_or_not t with ⟨j, hj⟩ | h
  · have e : (fun x => vxx D ε t x) = fun x => vxxblock D ε j t x :=
      funext fun x => vxx_eq_block D ε hj x
    rw [e]; exact continuous_vxxblock_x D ε j t
  · have e : (fun x => vxx D ε t x) = fun _ => (0 : ℝ) := funext fun x => vxx_eq_zero D ε h x
    rw [e]; exact continuous_const

theorem continuous_vt_x (ε t : ℝ) : Continuous fun x => vt D ε t x := by
  rcases mem_block_or_not t with ⟨j, hj⟩ | h
  · have e : (fun x => vt D ε t x) = fun x => vtblock D ε j t x :=
      funext fun x => vt_eq_block D ε hj x
    rw [e]; exact continuous_vtblock_x D ε j t
  · have e : (fun x => vt D ε t x) = fun _ => (0 : ℝ) := funext fun x => vt_eq_zero D ε h x
    rw [e]; exact continuous_const

theorem continuous_ux_x (ε t : ℝ) : Continuous fun x => ux D ε t x :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ux_x D ε t x).continuousAt

theorem continuous_uxx_x (ε t : ℝ) : Continuous fun x => uxx D ε t x := by
  show Continuous fun x : ℝ => D.ρ t * φ'' x + vxx D ε t x
  exact (continuous_const.mul continuous_φ'').add (continuous_vxx_x D ε t)

/-- For every `t`, `x ↦ (𝒜(t)u(t))(x)` is continuous (so `𝒜(t)u(t) ∈ H`, i.e.
`u(t) ∈ D(A_H(t))`, concretely). -/
theorem continuous_Au_x (ε t : ℝ) : Continuous (fun x => Au D ε t x) := by
  show Continuous fun x : ℝ => -(ε * βx D t x * ux D ε t x) - a D ε t x * uxx D ε t x
  exact (((continuous_const.mul (continuous_βx_x D t)).mul (continuous_ux_x D ε t)).neg).sub
    ((continuous_a_x D ε t).mul (continuous_uxx_x D ε t))

theorem continuous_ut_x (ε t : ℝ) : Continuous (fun x => ut D ε t x) := by
  show Continuous fun x : ℝ => D.ρ' t * φ x + vt D ε t x
  exact (continuous_const.mul continuous_φ).add (continuous_vt_x D ε t)

theorem continuous_f_x (ε t : ℝ) : Continuous (fun x => f D ε t x) := by
  have e : (fun x => f D ε t x) = fun x => ut D ε t x + Au D ε t x :=
    funext fun x => (pde D ε t x).symm
  rw [e]
  exact (continuous_ut_x D ε t).add (continuous_Au_x D ε t)

end LionsC12

end
