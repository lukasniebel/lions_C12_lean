module

public import LionsC12.Domains.Spaces
public import LionsC12.Spaces.Time

/-!
# From the divergence-form equation to a Lions variational solution

Section 6 of the paper constructs, on `ℝ^d` and on a domain `Ω`, functions `U`, `F` with
`U ∈ C([0,1];H¹₀) ∩ W^{1,1}(0,1;L²)`, `F ∈ C([0,1];L²)` and `∂ₜU - div(𝔟∇U) = F`, and then
identifies `U` as a Lions variational solution.  This last step is the same in both cases and is
collected here.

* `IsWeakSol 𝔟 F U G Q` — the data: `G = ∂ₜU ∈ L¹(0,1;L²)`, `Q = 𝔟∇U ∈ C(ℝ;L²)` and
  `-div Q(t) = F(t) - G(t)` for every `t`;
* `IsWeakSol.dual_eq` — `∂ₜU = F + div(𝔟∇U)`, which belongs to `C([0,1];H⁻¹)`;
* `IsWeakSol.hasDerivWithinAt` — `U ∈ C¹([0,1];H⁻¹)`, and `IsWeakSol.equation` — the equation
  holds in `H⁻¹` for every `t`;
* `IsWeakSol.isLionsSolutionΩ` — `U` is a Lions variational solution;
* `IsWeakSol.not_exists_L2_dual`, `IsWeakSol.not_exists_L2_hasWeakDeriv`,
  `IsWeakSol.not_exists_L2_form` — if `∂ₜU ∉ L²(0,1;L²)`, then neither `∂ₜU` nor `div(𝔟∇U)` is
  represented by a function in `L²(0,1;L²)`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- `U ∈ C(ℝ;H¹₀(Ω))` with `U(0) = 0` has the distributional derivative `G ∈ L¹(0,1;L²(Ω))`, and
`G - div Q = F` with the flux `Q = 𝔟∇U ∈ C(ℝ;L²(Ω))`. -/
structure IsWeakSol (Ω : Set (EuclideanSpace ℝ (Fin d))) (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → L2Ω d Ω) (U : ℝ → H10Ω d Ω) (G : ℝ → L2Ω d Ω) (Q : ℝ → L2Ωvec d Ω) : Prop where
  continuous_U : Continuous U
  continuous_F : Continuous F
  continuous_Q : Continuous Q
  zero : U 0 = 0
  integrableOn : IntegrableOn G (Ioo 0 1)
  hasWeakDeriv : HasWeakDeriv (fun t => valΩ d Ω (U t)) G
  flux : ∀ t, ⇑(Q t) =ᵐ[volume.restrict Ω] fun x => (𝔟 t x : ℂ) • gradΩ d Ω (U t) x
  weak : ∀ t w, ⟪gradΩ d Ω w, Q t⟫_ℂ = ⟪valΩ d Ω w, F t - G t⟫_ℂ

/-- `F + div Q ∈ H⁻¹(Ω)`. -/
def dualΩ (F : ℝ → L2Ω d Ω) (Q : ℝ → L2Ωvec d Ω) (t : ℝ) : Hm1Ω d Ω :=
  ofL2Ω d Ω (F t) - ofHL (gradΩ d Ω) (Q t)

theorem dualΩ_apply (F : ℝ → L2Ω d Ω) (Q : ℝ → L2Ωvec d Ω) (t : ℝ) (w : H10Ω d Ω) :
    dualΩ F Q t w = ⟪valΩ d Ω w, F t⟫_ℂ - ⟪gradΩ d Ω w, Q t⟫_ℂ := rfl

namespace IsWeakSol

variable {𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {F : ℝ → L2Ω d Ω} {U : ℝ → H10Ω d Ω}
  {G : ℝ → L2Ω d Ω} {Q : ℝ → L2Ωvec d Ω} (h : IsWeakSol Ω 𝔟 F U G Q)
include h

theorem form_eq (t : ℝ) (w : H10Ω d Ω) :
    formΩ d Ω 𝔟 t (U t) w = ⟪gradΩ d Ω w, Q t⟫_ℂ := by
  rw [inner_L2Ωvec_eq, formΩ]
  refine integral_congr_ae ?_
  filter_upwards [h.flux t] with x hx
  rw [hx, inner_smul_right]

/-- `∂ₜU = F + div(𝔟∇U)` in `H⁻¹(Ω)`. -/
theorem dual_eq (t : ℝ) : dualΩ F Q t = ofL2Ω d Ω (G t) := by
  ext w
  rw [dualΩ_apply, h.weak, inner_sub_right, sub_sub_cancel]
  rfl

theorem continuous_dual : Continuous (dualΩ F Q) :=
  ((ofHL (valΩ d Ω)).continuous.comp h.continuous_F).sub
    ((ofHL (gradΩ d Ω)).continuous.comp h.continuous_Q)

theorem continuous_val : Continuous fun t => valΩ d Ω (U t) :=
  (valΩ d Ω).continuous.comp h.continuous_U

theorem continuous_ofH10Ω : Continuous fun t => ofH10Ω d Ω (U t) :=
  (ofHL (valΩ d Ω)).continuous.comp h.continuous_val

theorem hasWeakDeriv_ofH10Ω : HasWeakDeriv (fun t => ofH10Ω d Ω (U t)) (dualΩ F Q) := by
  have h1 := HasWeakDeriv.map h.hasWeakDeriv
    (integrableOn_of_continuousOn_Icc h.continuous_val.continuousOn) h.integrableOn
    ((ofHL (valΩ d Ω)).restrictScalars ℝ)
  rw [show dualΩ F Q = _ from funext h.dual_eq]
  exact h1

/-- **`U ∈ C¹([0,1];H⁻¹(Ω))`**: the distributional derivative of `U` in `H⁻¹(Ω)` is
`F + div(𝔟∇U)`, which is continuous. -/
theorem hasDerivWithinAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s => ofH10Ω d Ω (U s)) (dualΩ F Q t) (Icc 0 1) t :=
  HasWeakDeriv.hasDerivWithinAt h.hasWeakDeriv_ofH10Ω h.continuous_ofH10Ω h.continuous_dual ht

/-- The equation in `H⁻¹(Ω)`, for every `t`. -/
theorem equation (t : ℝ) (w : H10Ω d Ω) :
    dualΩ F Q t w + formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (F t) w := by
  rw [h.form_eq, dualΩ_apply, sub_add_cancel]
  rfl

theorem isLionsSolutionΩ : IsLionsSolutionΩ d Ω 𝔟 F U :=
  ⟨memLp_of_continuousOn_Icc h.continuous_U.continuousOn, dualΩ F Q,
    memLp_of_continuousOn_Icc h.continuous_dual.continuousOn, h.hasWeakDeriv_ofH10Ω,
    Eventually.of_forall fun t w => h.equation t w, fun t => ofH10Ω d Ω (U t),
    h.continuous_ofH10Ω.continuousOn, Eventually.of_forall fun _ => rfl, by
      change ofH10Ω d Ω (U 0) = 0
      rw [h.zero, ofH10Ω_eq, map_zero, map_zero]⟩

/-- If `∂ₜU ∉ L²(0,1;L²(Ω))`, then no function in this space represents `∂ₜU` in `H⁻¹(Ω)`. -/
theorem not_exists_L2_dual (hΩ : IsOpen Ω) (hG : ¬ MemLp G 2 (volume.restrict (Ioo 0 1))) :
    ¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), dualΩ F Q t = ofL2Ω d Ω (g t) := by
  rintro ⟨g, hg, hae⟩
  refine hG (hg.ae_eq ?_)
  filter_upwards [hae] with t ht
  apply ofL2Ω_injective hΩ
  rw [← ht, h.dual_eq]

/-- If `∂ₜU ∉ L²(0,1;L²(Ω))`, then no function in this space is the distributional derivative of
`U`, even with values in `H⁻¹(Ω)`. -/
theorem not_exists_L2_hasWeakDeriv (hΩ : IsOpen Ω)
    (hG : ¬ MemLp G 2 (volume.restrict (Ioo 0 1))) :
    ¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
      HasWeakDeriv (fun t => ofH10Ω d Ω (U t)) (fun t => ofL2Ω d Ω (g t)) := by
  rintro ⟨g, hg, hw⟩
  have hgi : IntegrableOn g (Ioo 0 1) := hg.integrable one_le_two
  exact h.not_exists_L2_dual hΩ hG ⟨g, hg, HasWeakDeriv.ae_eq h.hasWeakDeriv_ofH10Ω hw
    (ae_eq_refl _) (integrableOn_of_continuousOn_Icc h.continuous_dual.continuousOn)
    ((ofHL (valΩ d Ω)).integrable_comp hgi)⟩

/-- If `∂ₜU ∉ L²(0,1;L²(Ω))`, then by the equation and `F ∈ L²(0,1;L²(Ω))` the elliptic part is
not in `L²(0,1;L²(Ω))` either. -/
theorem not_exists_L2_form (hΩ : IsOpen Ω) (hG : ¬ MemLp G 2 (volume.restrict (Ioo 0 1))) :
    ¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), ∀ w : H10Ω d Ω,
        formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (g t) w := by
  rintro ⟨g, hg, hae⟩
  refine h.not_exists_L2_dual hΩ hG ⟨fun t => F t - g t,
    (memLp_of_continuousOn_Icc h.continuous_F.continuousOn).sub hg, ?_⟩
  filter_upwards [hae] with t ht
  ext w
  have e := h.equation t w
  rw [ht w] at e
  rw [ofL2Ω_eq_ofHL, map_sub, sub_apply, ← ofL2Ω_eq_ofHL, ← ofL2Ω_eq_ofHL]
  linear_combination e

end IsWeakSol

end LionsC12
