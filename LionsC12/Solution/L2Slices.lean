module

public import LionsC12.Construction.Defs
public import LionsC12.Modes.Trig
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `L²(0,π)` norms of slices, and Poincaré's inequality for `C¹` functions

* `normSq_le_of_bound` — `‖d‖²_{L²(0,π)} ≤ π δ²` if `|d| ≤ δ` on `[0,π]`;
* `tendsto_normSq_sub_of_continuous` — a jointly continuous `g(t,x)` is continuous in `t` with
  values in `L²(0,π)`;
* `IsTest w w'` — `w ∈ C¹` with derivative `w'` and `w(0) = w(π) = 0`;
* `normSq_le_of_isTest` — Poincaré's inequality `‖w‖ ≤ π ‖w'‖` for such `w`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ## Auxiliary: slices of jointly continuous functions -/

private lemma cont_slice {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) (t : ℝ) :
    Continuous (g t) :=
  Continuous.uncurry_left (f := g) t hg

/-! ## From joint continuity to continuity with values in `L²(0,π)` -/

/-- Tube-lemma style uniformity on the compact `[0,π]`. -/
private lemma eventually_forall_abs_sub_lt {g : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ x : ℝ, ContinuousAt (fun q : ℝ × ℝ => g q.1 q.2) (t₀, x))
    (hg₀ : Continuous (g t₀)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in nhds t₀, ∀ x ∈ Set.Icc (0 : ℝ) π, |g t x - g t₀ x| < η := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro x _
  have h2 : ContinuousAt (fun z : ℝ × ℝ => g t₀ z.2) (t₀, x) :=
    (hg₀.comp continuous_snd).continuousAt
  have hcont : ContinuousAt (fun z : ℝ × ℝ => |g z.1 z.2 - g t₀ z.2|) (t₀, x) :=
    ((hg x).sub h2).abs
  have h0 : |g (t₀, x).1 (t₀, x).2 - g t₀ (t₀, x).2| < η := by simpa using hη
  exact hcont (gt_mem_nhds h0)

/-- `‖·‖²_{L²(0,π)} ≤ π · sup²`. -/
theorem normSq_le_of_bound {d : ℝ → ℝ} (hd : Continuous d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) π, |d x| ≤ δ) : normSq d ≤ π * δ ^ 2 := by
  have h1 : (∫ x in (0:ℝ)..π, d x ^ 2) ≤ ∫ _x in (0:ℝ)..π, δ ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ intervalIntegrable_const ?_
    · exact (by fun_prop : Continuous fun x : ℝ => d x ^ 2).intervalIntegrable 0 π
    · intro x hx
      have hb := h x hx
      nlinarith [abs_nonneg (d x), sq_abs (d x)]
  rw [intervalIntegral.integral_const] at h1
  simpa [normSq] using h1

private lemma eventually_normSq_sub_le {g : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ x : ℝ, ContinuousAt (fun q : ℝ × ℝ => g q.1 q.2) (t₀, x))
    (hslice : ∀ s : ℝ, Continuous (g s)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in nhds t₀, normSq (fun x => g t x - g t₀ x) ≤ η := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  have hδ0 : 0 < Real.sqrt (η / π) := Real.sqrt_pos.mpr (by positivity)
  have hδsq : Real.sqrt (η / π) ^ 2 = η / π := Real.sq_sqrt (by positivity)
  filter_upwards [eventually_forall_abs_sub_lt hg (hslice t₀) hδ0] with t ht
  have hc : Continuous fun x => g t x - g t₀ x := by
    have h1 := hslice t; have h2 := hslice t₀; fun_prop
  have hb := normSq_le_of_bound hc hδ0.le (fun x hx => (ht x hx).le)
  rw [hδsq] at hb
  calc normSq (fun x => g t x - g t₀ x) ≤ π * (η / π) := hb
    _ = η := by field_simp

/-- A jointly continuous function is continuous in time with values in `L²(0,π)`. -/
theorem tendsto_normSq_sub_of_continuous (g : ℝ → ℝ → ℝ)
    (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2)) (t₀ : ℝ) :
    Filter.Tendsto (fun t => normSq (fun x => g t x - g t₀ x)) (nhds t₀) (nhds 0) := by
  have hslice : ∀ s : ℝ, Continuous (g s) := fun s => cont_slice hg s
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_normSq_sub_le (fun _ => hg.continuousAt) hslice (half_pos hη)]
    with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normSq_nonneg _)]
  linarith

/-! ## Test functions and the Poincaré inequality -/

/-- Test functions in `V = H¹₀(0,π)`: `C¹` with zero boundary values; `‖w‖_V = √(normSq w')`. -/
structure IsTest (w w' : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ x, HasDerivAt w (w' x) x
  cont' : Continuous w'
  zero_left : w 0 = 0
  zero_right : w π = 0

theorem IsTest.continuous {w w' : ℝ → ℝ} (hw : IsTest w w') : Continuous w :=
  continuous_iff_continuousAt.2 fun x => (hw.hasDerivAt x).continuousAt

/-- Cauchy–Schwarz against the constant `1` on `[0,b]`. -/
private lemma sq_integral_le_mul {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..b, g x) ^ 2 ≤ b * ∫ x in (0:ℝ)..b, g x ^ 2 := by
  have iA : IntervalIntegrable (fun x : ℝ => g x ^ 2) MeasureTheory.volume 0 b :=
    (by fun_prop : Continuous fun x : ℝ => g x ^ 2).intervalIntegrable 0 b
  have iG : IntervalIntegrable g MeasureTheory.volume 0 b := hg.intervalIntegrable 0 b
  have expand : ∀ lam : ℝ, (∫ x in (0:ℝ)..b, (g x - lam) ^ 2)
      = (∫ x in (0:ℝ)..b, g x ^ 2) + (-(2 * lam)) * (∫ x in (0:ℝ)..b, g x) + (lam * lam) * b := by
    intro lam
    have iB : IntervalIntegrable (fun x : ℝ => (-(2 * lam)) * g x) MeasureTheory.volume 0 b :=
      (iG.const_mul _)
    have iC : IntervalIntegrable (fun _x : ℝ => lam * lam) MeasureTheory.volume 0 b :=
      intervalIntegrable_const
    have e : ∀ x : ℝ, (g x - lam) ^ 2 = g x ^ 2 + (-(2 * lam)) * g x + lam * lam := by
      intro x; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (iA.add iB) iC, intervalIntegral.integral_add iA iB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have key : ∀ lam : ℝ,
      0 ≤ b * (lam * lam) + (-2 * (∫ x in (0:ℝ)..b, g x)) * lam + (∫ x in (0:ℝ)..b, g x ^ 2) := by
    intro lam
    have h0 : (0 : ℝ) ≤ ∫ x in (0:ℝ)..b, (g x - lam) ^ 2 :=
      intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _
    rw [expand lam] at h0
    nlinarith [h0]
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-- Poincaré inequality on `(0,π)` with constant `π²`. -/
theorem normSq_le_of_isTest {w w' : ℝ → ℝ} (hw : IsTest w w') : normSq w ≤ π ^ 2 * normSq w' := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  have hwc := hw.continuous
  have hw'c : Continuous w' := hw.cont'
  have hFTC : ∀ x : ℝ, w x = ∫ y in (0:ℝ)..x, w' y := by
    intro x
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := w) (f' := w') (a := 0) (b := x) (fun y _ => hw.hasDerivAt y)
      (hw.cont'.intervalIntegrable 0 x)
    rw [this, hw.zero_left, sub_zero]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => w' y ^ 2) MeasureTheory.volume a b :=
    fun a b => (by fun_prop : Continuous fun y : ℝ => w' y ^ 2).intervalIntegrable a b
  have hkey : ∀ x ∈ Set.Icc (0:ℝ) π, w x ^ 2 ≤ π * normSq w' := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := hx.1
    have hxπ : x ≤ π := hx.2
    have h1 : (∫ y in (0:ℝ)..x, w' y) ^ 2 ≤ x * ∫ y in (0:ℝ)..x, w' y ^ 2 :=
      sq_integral_le_mul hx0 hw.cont'
    have h2 : (∫ y in (0:ℝ)..x, w' y ^ 2) + (∫ y in x..π, w' y ^ 2) = normSq w' := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (f := fun y : ℝ => w' y ^ 2) (a := 0) (b := x) (c := π)
        (hii 0 x) (hii x π)
      simpa [normSq] using this
    have h3 : (0:ℝ) ≤ ∫ y in x..π, w' y ^ 2 :=
      intervalIntegral.integral_nonneg hxπ fun _ _ => sq_nonneg _
    have h4 : (∫ y in (0:ℝ)..x, w' y ^ 2) ≤ normSq w' := by linarith
    have h5 : (0:ℝ) ≤ ∫ y in (0:ℝ)..x, w' y ^ 2 :=
      intervalIntegral.integral_nonneg hx0 fun _ _ => sq_nonneg _
    rw [hFTC x]
    nlinarith [h1, h4, h5]
  have h6 : normSq w ≤ ∫ _x in (0:ℝ)..π, π * normSq w' := by
    refine intervalIntegral.integral_mono_on hπ.le ?_ intervalIntegrable_const hkey
    exact (by fun_prop : Continuous fun x : ℝ => w x ^ 2).intervalIntegrable 0 π
  rw [intervalIntegral.integral_const] at h6
  simp only [sub_zero, smul_eq_mul] at h6
  calc normSq w ≤ π * (π * normSq w') := h6
    _ = π ^ 2 * normSq w' := by ring

end LionsC12

end
