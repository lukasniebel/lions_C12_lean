module

public import LionsC12.Spaces.Time
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 6.1: zero extension of a vanishing flux

Lemma 6.1 of the paper: if `q ∈ L¹(0,1;H¹(0,π))` has vanishing traces `q(t,0) = q(t,π) = 0`
for almost every `t`, then `∂ₓ(E₀q) = E₀(∂ₓq)` in `𝒟'((0,1) × ℝ)`, where `E₀` is the zero
extension in space: the spatial derivative of the extended flux has no Dirac masses at the
endpoints.

* `integral_mul_deriv_eq` — integration by parts on `(0,π)` with the boundary terms;
* `zero_extension_slice` — the statement for a function of `x` alone, i.e. for almost every `t`;
* `zero_extension_flux` — **Lemma 6.1**.

A function `q ∈ L¹(0,1;W^{1,1}(0,π))` (which contains `L¹(0,1;H¹(0,π))`) is given by its
representative which is absolutely continuous in `x`: for almost every `t`,
`q(t,x) = q(t,0) + ∫₀ˣ ∂ₓq(t,y) dy` on `[0,π]`, with `∂ₓq` integrable on `(0,1) × (0,π)`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology Real

/-- Fubini on the triangle on `[0,b]`: for `g ∈ L¹(0,b)` and `φ ∈ C¹(ℝ)`,
`∫₀ᵇ φ'(x) (∫₀ˣ g) dx = φ(b) ∫₀ᵇ g - ∫₀ᵇ φ g`. -/
theorem integral_deriv_mul_primitive {b : ℝ} (hb : 0 < b) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioc 0 b)) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in (0 : ℝ)..b, deriv φ x * ∫ y in (0 : ℝ)..x, g y
      = φ b * (∫ y in (0 : ℝ)..b, g y) - ∫ x in (0 : ℝ)..b, φ x * g x := by
  classical
  set μ : Measure ℝ := volume.restrict (Ioc 0 b) with hμ
  have hdc : Continuous (deriv φ) := hφ.continuous_deriv_one
  have hdint : Integrable (deriv φ) μ := hdc.integrableOn_Ioc
  set Fn : ℝ → ℝ → ℂ := fun x y => if y ≤ x then deriv φ x * g y else 0 with hFdef
  have hbase : Integrable (fun p : ℝ × ℝ => deriv φ p.1 * g p.2) (μ.prod μ) :=
    hdint.mul_prod hg
  have hmeasset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hprod : Integrable (Function.uncurry Fn) (μ.prod μ) := by
    have := hbase.indicator hmeasset
    refine this.congr ?_
    filter_upwards with p
    by_cases hp : p.2 ≤ p.1 <;> simp [hFdef, Function.uncurry, hp]
  have hIO : IntegrableOn (Function.uncurry Fn) (Set.uIoc 0 b ×ˢ Set.uIoc 0 b) := by
    rw [Set.uIoc_of_le hb.le, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hprod
  have hswap : ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Fn x y
      = ∫ y in (0 : ℝ)..b, ∫ x in (0 : ℝ)..b, Fn x y :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap hIO
  have hL : ∀ x ∈ Set.uIoc (0 : ℝ) b,
      deriv φ x * (∫ y in (0 : ℝ)..x, g y) = ∫ y in (0 : ℝ)..b, Fn x y := by
    intro x hx
    rw [Set.uIoc_of_le hb.le] at hx
    rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hb.le,
      ← integral_const_mul]
    have : ∀ y, Fn x y = Set.indicator (Set.Iic x) (fun y => deriv φ x * g y) y := by
      intro y; by_cases hy : y ≤ x <;> simp [hFdef, hy]
    simp only [this]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
      inf_eq_right.2 hx.2]
  have hR : ∀ y ∈ Set.uIoc (0 : ℝ) b,
      (∫ x in (0 : ℝ)..b, Fn x y) = (φ b - φ y) * g y := by
    intro y hy
    rw [Set.uIoc_of_le hb.le] at hy
    have : ∀ x, Fn x y = Set.indicator (Set.Ici y) (fun x => deriv φ x * g y) x := by
      intro x; by_cases hxy : y ≤ x <;> simp [hFdef, hxy]
    simp only [this]
    rw [intervalIntegral.integral_of_le hb.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Ioc 0 b ∩ Set.Ici y = Set.Icc y b := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨lt_of_lt_of_le hy.1 hx.1, hx.2⟩, hx.1⟩⟩
    rw [hset, ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable one_ne_zero x)
        (hdc.intervalIntegrable y b)]
  have hgI : IntervalIntegrable g volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 hg
  have hφg : IntervalIntegrable (fun x => φ x * g x) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc 0 b)).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine (hg.bdd_mul (c := C) hφ.continuous.aestronglyMeasurable.restrict ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  calc ∫ x in (0 : ℝ)..b, deriv φ x * ∫ y in (0 : ℝ)..x, g y
      = ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Fn x y :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hL)
    _ = ∫ y in (0 : ℝ)..b, ∫ x in (0 : ℝ)..b, Fn x y := hswap
    _ = ∫ y in (0 : ℝ)..b, (φ b - φ y) * g y :=
        intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hR)
    _ = φ b * (∫ y in (0 : ℝ)..b, g y) - ∫ x in (0 : ℝ)..b, φ x * g x := by
        simp_rw [sub_mul]
        rw [intervalIntegral.integral_sub (hgI.const_mul _) hφg,
          intervalIntegral.integral_const_mul]

/-- Integration by parts on `(0,π)`, with the boundary terms: for an absolutely continuous `q`,
`∫₀^π q ψ' = q(π)ψ(π) - q(0)ψ(0) - ∫₀^π ∂ₓq ψ`. -/
theorem integral_mul_deriv_eq {q qx : ℝ → ℂ} (hqx : IntegrableOn qx (Ioo 0 π))
    (hq : ∀ x ∈ Icc 0 π, q x = q 0 + ∫ y in (0 : ℝ)..x, qx y)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ioo 0 π, q x * deriv ψ x
      = q π * ψ π - q 0 * ψ 0 - ∫ x in Ioo 0 π, qx x * ψ x := by
  have hIoc : IntegrableOn qx (Ioc 0 π) := hqx.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hprim : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, qx y) (uIcc 0 π) :=
    intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).2 hIoc) left_mem_uIcc
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le, ← intervalIntegral.integral_of_le pi_pos.le]
  have h1 : ∫ x in (0 : ℝ)..π, q x * deriv ψ x
      = ∫ x in (0 : ℝ)..π, (q 0 * deriv ψ x + deriv ψ x * ∫ y in (0 : ℝ)..x, qx y) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le pi_pos.le] at hx
    rw [hq x hx]
    ring
  have h3 : IntervalIntegrable (fun x => deriv ψ x * ∫ y in (0 : ℝ)..x, qx y) volume 0 π :=
    (hdc.continuousOn.mul hprim).intervalIntegrable
  rw [h1, intervalIntegral.integral_add ((hdc.intervalIntegrable _ _).const_mul _) h3,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hψ.differentiable one_ne_zero x)
      (hdc.intervalIntegrable _ _),
    integral_deriv_mul_primitive pi_pos hIoc hψ, hq π ⟨pi_pos.le, le_rfl⟩]
  have h2 : ∫ x in (0 : ℝ)..π, ψ x * qx x = ∫ x in (0 : ℝ)..π, qx x * ψ x :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  rw [h2]
  ring

/-- Lemma 6.1 for a function of the spatial variable: if `q ∈ W^{1,1}(0,π)` and
`q(0) = q(π) = 0`, then `∂ₓ(E₀q) = E₀(∂ₓq)` on `ℝ`.  The test function only has to be `C¹`. -/
theorem zero_extension_slice {q qx : ℝ → ℂ} (hqx : IntegrableOn qx (Ioo 0 π))
    (hq : ∀ x ∈ Icc 0 π, q x = q 0 + ∫ y in (0 : ℝ)..x, qx y) (h0 : q 0 = 0) (hπ : q π = 0)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x, (Ioo 0 π).indicator q x * deriv ψ x = -∫ x, (Ioo 0 π).indicator qx x * ψ x := by
  have hE : ∀ g F : ℝ → ℂ, ∫ x, (Ioo 0 π).indicator g x * F x = ∫ x in Ioo 0 π, g x * F x := by
    intro g F
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo 0 π <;> simp [hx]
  rw [hE, hE, integral_mul_deriv_eq hqx hq hψ, h0, hπ]
  ring

/-- **Lemma 6.1** (zero extension of a vanishing flux).  Let `q ∈ L¹(0,1;W^{1,1}(0,π))`, given by
its representative which is absolutely continuous in `x` (`hqx`, `hq`), satisfy
`q(t,0) = q(t,π) = 0` for almost every `t ∈ (0,1)`.  Then
`-∫₀¹ ∫_ℝ E₀q ∂ₓψ dx dt = ∫₀¹ ∫_ℝ E₀(∂ₓq) ψ dx dt` for every `ψ` that is `C¹` in `x`; in
particular `∂ₓ(E₀q) = E₀(∂ₓq)` in `𝒟'((0,1) × ℝ)` (by Fubini the iterated integrals are the
double integrals for `ψ ∈ C_c^∞((0,1) × ℝ)`). -/
theorem zero_extension_flux {q qx : ℝ → ℝ → ℂ}
    (hqx : IntegrableOn (Function.uncurry qx) (Ioo 0 1 ×ˢ Ioo 0 π))
    (hq : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ x ∈ Icc 0 π,
      q t x = q t 0 + ∫ y in (0 : ℝ)..x, qx t y)
    (h0 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), q t 0 = 0)
    (hπ : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), q t π = 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ∀ t, ContDiff ℝ 1 (ψ t)) :
    -∫ t in Ioo (0 : ℝ) 1, ∫ x, (Ioo 0 π).indicator (q t) x * deriv (ψ t) x
      = ∫ t in Ioo (0 : ℝ) 1, ∫ x, (Ioo 0 π).indicator (qx t) x * ψ t x := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), IntegrableOn (qx t) (Ioo 0 π) := by
    have h := hqx
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h.prod_right_ae
  filter_upwards [hae, hq, h0, hπ] with t ht hqt h0t hπt
  rw [zero_extension_slice ht hqt h0t hπt (hψ t), neg_neg]

end LionsC12
