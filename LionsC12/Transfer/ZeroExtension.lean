module

public import LionsC12.Interval.Elements
public import LionsC12.Spaces.L2Op

/-!
# The zero extension `E₀` as a bounded operator

For a function `z` on `(0,π)` let `E₀z` be its zero extension to `ℝ`.  In the spaces of the
paper:

* `E0 : L²(0,π) → L²(ℝ)` (`coe_E0_of_ae`), with the left inverse `R0`, the restriction to `(0,π)`
  (`R0_E0`);
* `E0V : H¹₀(0,π) → H¹(ℝ)`, with `∂ₓ(E₀v) = E₀(∂ₓv)` (`val_E0V`, `dx_E0V`): this is the zero
  trace of the elements of `H¹₀(0,π)`.  Here `H¹(ℝ) = H¹₀(ℝ)`, the closure of `C¹_c(ℝ)`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate

/-! ### `E₀` on `L²` -/

theorem integral_indicator_sq {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    ∫ x in univ, ‖Iπ.indicator f x‖ ^ 2 = ∫ x in Iπ, ‖f x‖ ^ 2 := by
  rw [Measure.restrict_univ, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Iπ <;> simp [hx]

theorem isL2Op_E0 : IsL2Op (volume.restrict Iπ) (volume.restrict univ)
    (fun f : ℝ → ℂ => Iπ.indicator f) 1 where
  add f g := indicator_add _ f g
  smul c f := indicator_const_smul _ c f
  congr h := by
    rw [Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h] with x hx
    by_cases hxI : x ∈ Iπ
    · rw [indicator_of_mem hxI, indicator_of_mem hxI, hx hxI]
    · rw [indicator_of_notMem hxI, indicator_of_notMem hxI]
  memLp h := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 h
  bound _ := by rw [one_mul, integral_indicator_sq]

/-- The zero extension `E₀ : L²(0,π) → L²(ℝ)`. -/
def E0 : L2 Iπ →L[ℂ] L2 univ := isL2Op_E0.toCLM

theorem coe_E0_of_ae {h : L2 Iπ} {g : ℝ → ℂ} (e : h =ᵐ[volume.restrict Iπ] g) :
    ⇑(E0 h) =ᵐ[volume.restrict univ] Iπ.indicator g := isL2Op_E0.coe_toCLM_of_ae e

theorem isL2Op_R0 : IsL2Op (volume.restrict univ) (volume.restrict Iπ) (fun f : ℝ → ℂ => f) 1 where
  add _ _ := rfl
  smul _ _ := rfl
  congr h := ae_mono (Measure.restrict_mono (subset_univ _) le_rfl) h
  memLp h := h.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  bound {f} h := by
    rw [one_mul]
    refine integral_mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
      (Eventually.of_forall fun x => sq_nonneg _) ?_
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-- The restriction `L²(ℝ) → L²(0,π)`. -/
def R0 : L2 univ →L[ℂ] L2 Iπ := isL2Op_R0.toCLM

/-- The restriction of `E₀h` to `(0,π)` is `h`. -/
theorem R0_E0 (h : L2 Iπ) : R0 (E0 h) = h := by
  apply Lp.ext
  filter_upwards [isL2Op_R0.coe_toCLM_of_ae (coe_E0_of_ae (ae_eq_refl h)),
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  exact hx.trans (indicator_of_mem hxI _)

/-! ### `E₀` on `H¹₀` -/

theorem IsTestFun.indicator_eq {φ : ℝ → ℂ} (hφ : IsTestFun Iπ φ) : Iπ.indicator φ = φ :=
  indicator_eq_self.2 fun _ hx => by
    by_contra h
    exact hx (hφ.eq_zero_of_notMem h)

theorem IsTestFun.indicator_deriv_eq {φ : ℝ → ℂ} (hφ : IsTestFun Iπ φ) :
    Iπ.indicator (deriv φ) = deriv φ :=
  indicator_eq_self.2 fun _ hx => by
    by_contra h
    exact hx (hφ.deriv_eq_zero_of_notMem h)

/-- The zero extension of a test function on `(0,π)` is a test function on `ℝ`. -/
theorem graphMap_E0_mem (p : WithLp 2 (L2 Iπ × L2 Iπ)) (hp : p ∈ testGraph Iπ) :
    graphMap E0 0 E0 p ∈ testGraph univ := by
  obtain ⟨φ, h1, h2, h3, e1, e2⟩ := hp
  have hφ : IsTestFun Iπ φ := ⟨h1, h2, h3⟩
  refine ⟨φ, h1, h2, subset_univ _, ?_, ?_⟩
  · have := coe_E0_of_ae e1
    rwa [hφ.indicator_eq] at this
  · have := coe_E0_of_ae e2
    rw [hφ.indicator_deriv_eq] at this
    rw [graphMap_apply]
    simpa only [zero_apply, zero_add] using this

/-- The zero extension `E₀ : H¹₀(0,π) → H¹(ℝ)`. -/
def E0V : H10 Iπ →L[ℂ] H10 univ :=
  closureMap (testGraph Iπ) (testGraph univ) (graphMap E0 0 E0) graphMap_E0_mem

theorem val_E0V (v : H10 Iπ) : val univ (E0V v) = E0 (val Iπ v) := rfl

/-- **`∂ₓ(E₀v) = E₀(∂ₓv)`** for `v ∈ H¹₀(0,π)`. -/
theorem dx_E0V (v : H10 Iπ) : dx univ (E0V v) = E0 (dx Iπ v) := by
  change (0 : L2 Iπ →L[ℂ] L2 univ) (val Iπ v) + E0 (dx Iπ v) = _
  rw [zero_apply, zero_add]

end LionsC12
