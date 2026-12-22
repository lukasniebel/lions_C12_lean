module

public import LionsC12.Interval.Theorem
public import LionsC12.Transfer.FluxExtension
public import LionsC12.Transfer.ZeroExtension

/-!
# Proposition 6.2: the counterexample on the real line

With `ũ = E₀u` and `f̃ = E₀f`:

* `qH` — the flux `q(t) = 𝔞(t)∂ₓu(t) ∈ H`, continuous in time (`continuous_qH`);
* `weak_line` — `∂ₓ(E₀q) = E₀(∂ₓq)`, that is `⟨∂ₓw, E₀q(t)⟩ = ⟨w, E₀(𝒜(t)u(t))⟩` for every
  `w ∈ H¹(ℝ)`: by the equation `∂ₓq = ∂ₜu - f`, the flux has vanishing traces, since the first
  derivatives of `φ` and `p_K` vanish at the endpoints, and Lemma 6.1 applies;
* `isLionsSolution_line` — `ũ` is a Lions variational solution on `ℝ` with forcing `f̃`;
* `line_counterexample` — **Proposition 6.2**.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal

variable (D : Cutoffs)

/-! ### The flux -/

/-- Multiplication by the coefficient preserves continuity in time with values in `H`, since
`𝔞 ∈ C^{0,1/2}(ℝ;L^∞)`. -/
theorem continuous_mulL2_a {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {g : ℝ → L2 Iπ}
    (hg : Continuous g) : Continuous fun t => mulL2 (a D ε t) (continuous_a_x D ε t) (g t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ t, ‖mulL2 (a D ε t) (continuous_a_x D ε t) (g t)
      - mulL2 (a D ε t₀) (continuous_a_x D ε t₀) (g t₀)‖
      ≤ 481 / 480 * ‖g t - g t₀‖ + 2 * |ε| * Cβ D * Real.sqrt |t - t₀| * ‖g t₀‖ := by
    intro t
    have e : mulL2 (a D ε t) (continuous_a_x D ε t) (g t)
        - mulL2 (a D ε t₀) (continuous_a_x D ε t₀) (g t₀)
        = mulL2 (a D ε t) (continuous_a_x D ε t) (g t - g t₀)
          + mulL2 (fun x => a D ε t x - a D ε t₀ x)
            ((continuous_a_x D ε t).sub (continuous_a_x D ε t₀)) (g t₀) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (mulL2 (a D ε t) (continuous_a_x D ε t) (g t))
          (mulL2 (a D ε t₀) (continuous_a_x D ε t₀) (g t₀)),
        Lp.coeFn_add (mulL2 (a D ε t) (continuous_a_x D ε t) (g t - g t₀))
          (mulL2 (fun x => a D ε t x - a D ε t₀ x)
            ((continuous_a_x D ε t).sub (continuous_a_x D ε t₀)) (g t₀)),
        coe_mulL2 (continuous_a_x D ε t) (g t), coe_mulL2 (continuous_a_x D ε t₀) (g t₀),
        coe_mulL2 (continuous_a_x D ε t) (g t - g t₀),
        coe_mulL2 (c := fun x => a D ε t x - a D ε t₀ x)
          ((continuous_a_x D ε t).sub (continuous_a_x D ε t₀)) (g t₀),
        Lp.coeFn_sub (g t) (g t₀)] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, Pi.sub_apply, Pi.add_apply, h3, h4, h5, h6, h7, Pi.sub_apply]
      push_cast
      ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_mulL2_le _ (fun x _ => abs_a_le D hε0 hε1 t x) _)
      (norm_mulL2_le _ (fun x _ => abs_a_sub_le D ε t₀ t x) _))
  refine squeeze_zero (fun t => norm_nonneg _) hb ?_
  have hc : Continuous fun t => 481 / 480 * ‖g t - g t₀‖
      + 2 * |ε| * Cβ D * Real.sqrt |t - t₀| * ‖g t₀‖ := by fun_prop
  simpa using hc.tendsto t₀

/-- The flux `q(t) = 𝔞(t,·)∂ₓu(t) ∈ H`. -/
def qH (ε t : ℝ) : L2 Iπ := mulL2 (a D ε t) (continuous_a_x D ε t) (dx Iπ (uV D ε t))

theorem qH_eq (ε t : ℝ) : qH D ε t
    = toL2c (fun x => a D ε t x * ux D ε t x)
      ((continuous_a_x D ε t).mul (continuous_ux_x D ε t)) := by
  rw [qH, dx_uV, mulL2_toL2c]

theorem continuous_qH {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Continuous (qH D ε) :=
  continuous_mulL2_a D hε0 hε1 ((dx Iπ).continuous.comp (continuous_uV D hε0))

/-! ### `∂ₓ(E₀q) = E₀(∂ₓq)` -/

/-- **`∂ₓ(E₀q) = E₀(∂ₓq)` on `ℝ` for the flux `q(t) = 𝔞(t)∂ₓu(t)`**, with
`∂ₓq = ∂ₜu - f = -𝒜(t)u(t)`: `⟨∂ₓw, E₀q(t)⟩ = ⟨w, E₀(𝒜(t)u(t))⟩` for every `w ∈ H¹(ℝ)`.  Both
traces of `q(t)` vanish, since `∂ₓu(t,0) = ∂ₓu(t,π) = 0`, so this is Lemma 6.1. -/
theorem weak_line (ε t : ℝ) (w : H10 univ) :
    ⟪dx univ w, E0 (qH D ε t)⟫_ℂ = ⟪val univ w, E0 (AuH D ε t)⟫_ℂ := by
  set Λ : WithLp 2 (L2 univ × L2 univ) →L⋆[ℂ] ℂ :=
    (innerSLFlip ℂ (E0 (qH D ε t))).comp (WithLp.sndL 2 ℂ (L2 univ) (L2 univ))
      - (innerSLFlip ℂ (E0 (AuH D ε t))).comp (WithLp.fstL 2 ℂ (L2 univ) (L2 univ)) with hΛ
  have hval : ∀ p : WithLp 2 (L2 univ × L2 univ),
      Λ p = ⟪(WithLp.ofLp p).2, E0 (qH D ε t)⟫_ℂ - ⟪(WithLp.ofLp p).1, E0 (AuH D ε t)⟫_ℂ :=
    fun p => rfl
  have h0 : ∀ p ∈ testGraph univ, Λ p = 0 := by
    rintro p ⟨φ, h1, h2, h3, e1, e2⟩
    set q : ℝ → ℂ := fun x => ((a D ε t x * ux D ε t x : ℝ) : ℂ) with hq
    set qx : ℝ → ℂ := fun x => ((-(Au D ε t x) : ℝ) : ℂ) with hqx
    have hqxc : Continuous qx := continuous_cplx (continuous_Au_x D ε t).neg
    have hqd : ∀ x, HasDerivAt q (qx x) x := fun x => (hasDerivAt_flux D ε t x).ofReal_comp
    have hψ : ContDiff ℝ 1 fun x => conj (φ x) :=
      (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp h1
    have hψd : deriv (fun x => conj (φ x)) = fun x => conj (deriv φ x) := funext fun x =>
      ((h1.differentiable one_ne_zero x).hasDerivAt.star).deriv
    have key := zero_extension_slice (q := q) (qx := qx)
      (hqxc.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
      (fun x _ => by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hqd y)
          (hqxc.intervalIntegrable _ _), add_sub_cancel])
      (by simp only [hq, ux_zero_left, mul_zero, Complex.ofReal_zero])
      (by simp only [hq, ux_zero_right, mul_zero, Complex.ofReal_zero]) hψ
    rw [hψd] at key
    have eq1 : ⟪(WithLp.ofLp p).2, E0 (qH D ε t)⟫_ℂ
        = ∫ x, Iπ.indicator q x * conj (deriv φ x) := by
      rw [inner_L2_eq, ← setIntegral_univ (f := fun x => Iπ.indicator q x * _)]
      refine integral_congr_ae ?_
      rw [qH_eq]
      filter_upwards [e2, coe_E0_of_ae (coe_toL2c
        (g := fun x => a D ε t x * ux D ε t x)
        ((continuous_a_x D ε t).mul (continuous_ux_x D ε t)))] with x hx hx'
      rw [hx, hx', mul_comm]
    have eq2 : ⟪(WithLp.ofLp p).1, E0 (AuH D ε t)⟫_ℂ
        = -∫ x, Iπ.indicator qx x * conj (φ x) := by
      rw [inner_L2_eq, ← integral_neg, ← setIntegral_univ (f := fun x => -(Iπ.indicator qx x * _))]
      refine integral_congr_ae ?_
      filter_upwards [e1, coe_E0_of_ae (coe_toL2c (continuous_Au_x D ε t))] with x hx hx'
      rw [hx, AuH, hx']
      by_cases hxI : x ∈ Iπ
      · rw [indicator_of_mem hxI, indicator_of_mem hxI, hqx]
        push_cast
        ring
      · rw [indicator_of_notMem hxI, indicator_of_notMem hxI]
        ring
    rw [hval, eq1, eq2, key, sub_self]
  have := eq_zero_of_testGraph Λ h0 w
  rw [hval, sub_eq_zero] at this
  exact this

/-! ### The solution on `ℝ` -/

/-- `ũ = E₀u`. -/
def uL (ε t : ℝ) : H10 univ := E0V (uV D ε t)

/-- `f̃ = E₀f`. -/
def fL (ε t : ℝ) : L2 univ := E0 (fH D ε t)

/-- `ũ' = f̃ + ∂ₓ(𝔞∂ₓũ) ∈ H⁻¹(ℝ)`. -/
def uL' (ε t : ℝ) : Hm1 univ := ofL2 univ (fL D ε t) - ofHL (dx univ) (E0 (qH D ε t))

theorem continuous_uL {ε : ℝ} (hε0 : 0 ≤ ε) : Continuous (uL D ε) :=
  E0V.continuous.comp (continuous_uV D hε0)

theorem continuous_fL {ε : ℝ} (hε0 : 0 ≤ ε) : Continuous (fL D ε) :=
  E0.continuous.comp (continuous_fH D hε0)

theorem continuous_uL' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Continuous (uL' D ε) :=
  ((ofHL (val univ)).continuous.comp (continuous_fL D hε0)).sub
    ((ofHL (dx univ)).continuous.comp (E0.continuous.comp (continuous_qH D hε0 hε1)))

/-- **`∂ₜũ = E₀(∂ₜu)`**: `E₀(∂ₜu) - ∂ₓ(E₀q) = E₀(∂ₜu) - E₀(∂ₓq) = E₀f`. -/
theorem uL'_eq (ε t : ℝ) : uL' D ε t = ofL2 univ (E0 (utH D ε t)) := by
  ext w
  change ⟪val univ w, fL D ε t⟫_ℂ - ⟪dx univ w, E0 (qH D ε t)⟫_ℂ = ⟪val univ w, E0 (utH D ε t)⟫_ℂ
  rw [weak_line, ← inner_sub_right, fL, ← map_sub, ← utH_add_AuH, add_sub_cancel_right]

/-- `𝔞∂ₓũ = E₀q`, since `∂ₓũ = E₀(∂ₓu)` and `𝔞` is defined on the whole line. -/
theorem form_uL (ε t : ℝ) (w : H10 univ) :
    form univ (a D ε) t (uL D ε t) w = ⟪dx univ w, E0 (qH D ε t)⟫_ℂ := by
  rw [inner_L2_eq, form, uL, dx_E0V]
  refine integral_congr_ae ?_
  filter_upwards [coe_E0_of_ae (ae_eq_refl (dx Iπ (uV D ε t))),
    coe_E0_of_ae (coe_mulL2 (continuous_a_x D ε t) (dx Iπ (uV D ε t)))] with x h1 h2
  rw [h1, qH, h2]
  by_cases hx : x ∈ Iπ
  · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring

/-- `∂ₜũ - ∂ₓ(𝔞∂ₓũ) = f̃` in `H⁻¹(ℝ)`, for every `t`. -/
theorem equation_uL (ε t : ℝ) (w : H10 univ) :
    uL' D ε t w + form univ (a D ε) t (uL D ε t) w = ofL2 univ (fL D ε t) w := by
  rw [form_uL]
  change ⟪val univ w, fL D ε t⟫_ℂ - ⟪dx univ w, E0 (qH D ε t)⟫_ℂ + _ = ⟪val univ w, fL D ε t⟫_ℂ
  rw [sub_add_cancel]

theorem uL_zero (ε : ℝ) : uL D ε 0 = 0 := by rw [uL, uV_zero, map_zero]

theorem integrableOn_E0_utH {ε : ℝ} (hε0 : 0 ≤ ε) :
    IntegrableOn (fun t => E0 (utH D ε t)) (Ioo 0 1) :=
  E0.integrable_comp (integrableOn_utH D hε0)

/-- `E₀` maps `W^{1,1}(0,1;H)` into `W^{1,1}(0,1;L²(ℝ))` and commutes with the distributional
derivative in time. -/
theorem hasWeakDeriv_val_uL {ε : ℝ} (hε0 : 0 ≤ ε) :
    HasWeakDeriv (fun t => val univ (uL D ε t)) (fun t => E0 (utH D ε t)) :=
  HasWeakDeriv.map (hasWeakDeriv_val_uV D hε0)
    (integrableOn_of_continuousOn_Icc ((val Iπ).continuous.comp (continuous_uV D hε0)).continuousOn)
    (integrableOn_utH D hε0) (E0.restrictScalars ℝ)

theorem hasWeakDeriv_ofH10_uL {ε : ℝ} (hε0 : 0 ≤ ε) :
    HasWeakDeriv (fun t => ofH10 univ (uL D ε t)) (uL' D ε) := by
  have h := HasWeakDeriv.map (hasWeakDeriv_val_uL D hε0)
    (integrableOn_of_continuousOn_Icc
      ((val univ).continuous.comp (continuous_uL D hε0)).continuousOn)
    (integrableOn_E0_utH D hε0) ((ofHL (val univ)).restrictScalars ℝ)
  rw [show uL' D ε = _ from funext (uL'_eq D ε)]
  exact h

/-- `ũ` is a Lions variational solution on `ℝ` with forcing `f̃` and `ũ(0) = 0`. -/
theorem isLionsSolution_line {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsLionsSolution univ (a D ε) (fL D ε) (uL D ε) :=
  ⟨memLp_of_continuousOn_Icc (continuous_uL D hε0).continuousOn, uL' D ε,
    memLp_of_continuousOn_Icc (continuous_uL' D hε0 hε1).continuousOn,
    hasWeakDeriv_ofH10_uL D hε0, Eventually.of_forall fun t w => equation_uL D ε t w,
    fun t => ofH10 univ (uL D ε t),
    ((ofHL (val univ)).continuous.comp
      ((val univ).continuous.comp (continuous_uL D hε0))).continuousOn,
    Eventually.of_forall fun _ => rfl, by
      change ofH10 univ (uL D ε 0) = 0
      rw [uL_zero, ofH10_eq, map_zero, map_zero]⟩

/-- `∂ₜũ ∉ L²(0,1;L²(ℝ))`: the restriction of `∂ₜũ` to `(0,π)` is `∂ₜu ∉ L²(0,1;H)`. -/
theorem not_memLp_E0_utH {ε : ℝ} (hε0 : 0 < ε) :
    ¬ MemLp (fun t => E0 (utH D ε t)) 2 (volume.restrict (Ioo 0 1)) := by
  intro h
  refine not_memLp_utH D hε0 ((memLp_congr_ae (Eventually.of_forall fun t => ?_)).1
    (R0.comp_memLp' h))
  exact R0_E0 _

/-- **Proposition 6.2** (counterexample on the real line).  For `0 < ε ≤ 1` the coefficient `𝔞` is
measurable, bounded, uniformly elliptic and belongs to `C^{0,1/2}([0,1];L^∞(ℝ))`; `ũ = E₀u` is the
unique Lions variational solution on `ℝ` with forcing `f̃ = E₀f ∈ L²(0,1;L²(ℝ))` and initial value
`0`; and `∂ₜũ ∉ L²(0,1;L²(ℝ))`: no function in this space is the distributional derivative of `ũ`,
even with values in `H⁻¹(ℝ)`. -/
theorem line_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (Function.uncurry (a D ε)) ∧
    (∀ t x, 479 / 480 ≤ a D ε t x ∧ a D ε t x ≤ 481 / 480) ∧
    (∃ C : ℝ, ∀ s t, eLpNorm (fun x => a D ε t x - a D ε s x) ∞ volume
      ≤ ENNReal.ofReal (C * |t - s| ^ (1 / 2 : ℝ))) ∧
    MemLp (fL D ε) 2 (volume.restrict (Ioo 0 1)) ∧
    IsLionsSolution univ (a D ε) (fL D ε) (uL D ε) ∧
    (∀ w : ℝ → H10 univ, IsLionsSolution univ (a D ε) (fL D ε) w →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), w t = uL D ε t) ∧
    ¬ ∃ g : ℝ → L2 univ, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
      HasWeakDeriv (fun t => ofH10 univ (uL D ε t)) (fun t => ofL2 univ (g t)) := by
  refine ⟨(continuous_a D ε).measurable, fun t x => ⟨a_ge D hε0.le hε1 t x, a_le D hε0.le hε1 t x⟩,
    ⟨2 * |ε| * Cβ D, fun s t => ?_⟩,
    memLp_of_continuousOn_Icc (continuous_fL D hε0.le).continuousOn,
    isLionsSolution_line D hε0.le hε1, fun w hw => ?_, ?_⟩
  · refine eLpNorm_top_le_of_forall
      ((continuous_a_x D ε t).sub (continuous_a_x D ε s)).aestronglyMeasurable fun x => ?_
    rw [← Real.sqrt_eq_rpow]
    exact abs_a_sub_le D ε s t x
  · exact isLionsSolution_unique isOpen_univ (fun t => isBoundedCoeff_a D hε0.le hε1 t)
      (a_nonneg D hε0.le hε1) hw (isLionsSolution_line D hε0.le hε1)
  · rintro ⟨g, hg, hw⟩
    have hgi : IntegrableOn g (Ioo 0 1) := hg.integrable one_le_two
    have h := HasWeakDeriv.ae_eq hw (hasWeakDeriv_ofH10_uL D hε0.le) (ae_eq_refl _)
      ((ofHL (val univ)).integrable_comp hgi)
      (integrableOn_of_continuousOn_Icc (continuous_uL' D hε0.le hε1).continuousOn)
    refine not_memLp_E0_utH D hε0 (hg.ae_eq ?_)
    filter_upwards [h] with t ht
    apply ofL2_injective isOpen_univ
    rw [ht, uL'_eq]

end LionsC12
