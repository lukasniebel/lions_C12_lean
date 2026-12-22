module

public import LionsC12.Domains.Localisation
public import LionsC12.Domains.FullSpace

/-!
# The coefficient on a domain

The rescaled coefficient of the proof of Corollary 1.2 of the paper,
`𝔟(t,x) = 𝔞(r⁻²t, r⁻¹(x - x₀)₁)` and `𝔅 = 𝔟 Id`:

* `dB_bounds` — `479/480 ≤ 𝔟 ≤ 481/480` for `0 ≤ ε ≤ 1`;
* `eLpNorm_isoCoeff_sub_id_le`, `eLpNorm_isoCoeff_sub_le` — `‖𝔅(t) - Id‖_{L^∞(Ω)} ≤ ε/480` and
  `‖𝔅(t) - 𝔅(s)‖_{L^∞(Ω)} ≤ 2εC_β r⁻¹ |t-s|^{1/2}` in operator norm, i.e. the bound
  `‖𝔅 - Id‖_{C^{0,1/2}([0,1];L^∞(Ω))} ≤ C r⁻¹ ε`;
* `eLpNorm_a_sub_le_isoCoeff` — `‖𝔅(r²σ) - 𝔅(r²τ)‖_{L^∞(Ω)} ≥ ‖𝔞(σ) - 𝔞(τ)‖_{L^∞(0,π)}`, since
  `x₀ + rK ⊂ Ω`;
* `not_holder_dB` — hence, by Proposition 3.3, `𝔅` belongs to no space
  `C^{0,α}([0,1];L^∞(Ω))` with `α > 1/2`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal

/-- The essential supremum on an open set of a function whose norm is `|g|`, `g` continuous,
dominates `|g(x₀)|` at every point `x₀` of the set. -/
theorem abs_le_of_eLpNorm_top_le {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup F] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F}
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) {g : E → ℝ} (hg : Continuous g)
    (hfg : ∀ x, ‖f x‖ = |g x|) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f ∞ (μ.restrict Ω) ≤ ENNReal.ofReal M)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) : |g x₀| ≤ M := by
  rw [eLpNorm_exponent_top hf] at h
  have hae : ∀ᵐ x ∂(μ.restrict Ω), |g x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ.restrict Ω) (f := f)] with x hx
    have h1 := hx.trans h
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM, hfg x] at h1
    exact h1
  by_contra hlt
  push Not at hlt
  have hmeas : MeasurableSet {x | M < |g x|} :=
    (isOpen_lt continuous_const (continuous_abs.comp hg)).measurableSet
  have hSo : IsOpen (Ω ∩ {x | M < |g x|}) :=
    hΩ.inter (isOpen_lt continuous_const (continuous_abs.comp hg))
  have hpos : 0 < μ (Ω ∩ {x | M < |g x|}) := hSo.measure_pos μ ⟨x₀, hx₀, hlt⟩
  have hzero : (μ.restrict Ω) {x | M < |g x|} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx h'
    exact absurd h' (not_lt.2 hx)
  rw [Measure.restrict_apply hmeas, inter_comm] at hzero
  exact absurd hzero hpos.ne'

variable (D : Cutoffs) {n : ℕ}

/-- The scalar coefficient `𝔟(t,x) = 𝔞(r⁻²t, z₁)`, `z = r⁻¹(x - x₀)`. -/
def dB (ε r : ℝ) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := bT D n ε (t / r ^ 2) (dilz r x₀ x)

variable {ε r : ℝ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))

theorem measurable_dB (ε r : ℝ) : Measurable (Function.uncurry (dB D ε r x₀)) :=
  ((continuous_a D ε).comp ((continuous_fst.div_const _).prodMk
    (continuous_head.comp ((continuous_dilz r x₀).comp continuous_snd)))).measurable

theorem continuous_dB_x (ε r t : ℝ) : Continuous (dB D ε r x₀ t) :=
  (continuous_bT_x D ε _).comp (continuous_dilz r x₀)

theorem dB_bounds (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    479 / 480 ≤ dB D ε r x₀ t x ∧ dB D ε r x₀ t x ≤ 481 / 480 :=
  ⟨a_ge D hε0 hε1 _ _, a_le D hε0 hε1 _ _⟩

theorem isBoundedCoeffΩ_dB (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ) :
    IsBoundedCoeffΩ (dB D ε r x₀) t (481 / 480) where
  measurable := (continuous_dB_x D x₀ ε r t).measurable
  bound _ := abs_a_le D hε0 hε1 _ _

theorem abs_dB_sub_le (ε : ℝ) (hr : 0 < r) (s t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |dB D ε r x₀ t x - dB D ε r x₀ s x| ≤ 2 * |ε| * Cβ D / r * |t - s| ^ (1 / 2 : ℝ) := by
  refine (abs_a_sub_le D ε (s / r ^ 2) (t / r ^ 2) _).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hr 2), Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq hr.le, ← Real.sqrt_eq_rpow]
  ring

variable (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))

theorem aestronglyMeasurable_isoCoeff_sub (ε r s t : ℝ) :
    AEStronglyMeasurable (fun x => isoCoeff (dB D ε r x₀) t x - isoCoeff (dB D ε r x₀) s x)
      (volume.restrict Ω) := by
  refine Continuous.aestronglyMeasurable ?_
  simp only [isoCoeff_sub]
  exact ((continuous_dB_x D x₀ ε r t).sub (continuous_dB_x D x₀ ε r s)).smul continuous_const

theorem isoCoeff_sub_id {d : ℕ} (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isoCoeff 𝔟 t x - ContinuousLinearMap.id ℝ _
      = (𝔟 t x - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [isoCoeff, sub_smul]

theorem eLpNorm_isoCoeff_sub_id_le (hε0 : 0 ≤ ε) (t : ℝ) :
    eLpNorm (fun x => isoCoeff (dB D ε r x₀) t x - ContinuousLinearMap.id ℝ _) ∞
      (volume.restrict Ω) ≤ ENNReal.ofReal (ε / 480) := by
  have hm : AEStronglyMeasurable
      (fun x => isoCoeff (dB D ε r x₀) t x - ContinuousLinearMap.id ℝ _) (volume.restrict Ω) := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [isoCoeff_sub_id]
    exact ((continuous_dB_x D x₀ ε r t).sub continuous_const).smul continuous_const
  rw [eLpNorm_exponent_top hm]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  rw [isoCoeff_sub_id, norm_smul_id]
  exact abs_a_sub_one_le D hε0 _ _

theorem eLpNorm_isoCoeff_sub_le (ε : ℝ) (hr : 0 < r) (s t : ℝ) :
    eLpNorm (fun x => isoCoeff (dB D ε r x₀) t x - isoCoeff (dB D ε r x₀) s x) ∞
      (volume.restrict Ω) ≤ ENNReal.ofReal (2 * |ε| * Cβ D / r * |t - s| ^ (1 / 2 : ℝ)) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_isoCoeff_sub D x₀ Ω ε r s t)]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  rw [isoCoeff_sub, norm_smul_id]
  exact abs_dB_sub_le D x₀ ε hr s t x

variable {Ω}

/-- **The increments of `𝔅` on `Ω` dominate those of `𝔞` on `(0,π)`**: since `x₀ + rK ⊂ Ω`, and
`K` contains the points `(z₁,0)` with `0 < z₁ < π`,
`‖𝔅(r²σ) - 𝔅(r²τ)‖_{L^∞(Ω)} ≥ ‖𝔞(σ) - 𝔞(τ)‖_{L^∞(0,π)}`. -/
theorem eLpNorm_a_sub_le_isoCoeff (hΩ : IsOpen Ω) (hr : 0 < r)
    (hK : ∀ z₁ ∈ Ioo 0 π, x₀ + r • EuclideanSpace.single 0 z₁ ∈ Ω) (ε σ τ : ℝ) :
    eLpNorm (fun x => a D ε σ x - a D ε τ x) ∞ (volume.restrict (Ioo 0 π))
      ≤ eLpNorm (fun x => isoCoeff (dB D ε r x₀) (r ^ 2 * σ) x
          - isoCoeff (dB D ε r x₀) (r ^ 2 * τ) x) ∞ (volume.restrict Ω) := by
  set N := eLpNorm (fun x => isoCoeff (dB D ε r x₀) (r ^ 2 * σ) x
    - isoCoeff (dB D ε r x₀) (r ^ 2 * τ) x) ∞ (volume.restrict Ω) with hN
  rcases eq_or_ne N ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  rw [eLpNorm_exponent_top (aestronglyMeasurable_a_sub D ε σ τ _), ← ENNReal.ofReal_toReal htop]
  refine eLpNormEssSup_le_of_ae_bound ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun z₁ hz₁ => ?_))
  have key := abs_le_of_eLpNorm_top_le hΩ
    (aestronglyMeasurable_isoCoeff_sub D x₀ Ω ε r (r ^ 2 * τ) (r ^ 2 * σ))
    ((continuous_dB_x D x₀ ε r _).sub (continuous_dB_x D x₀ ε r _))
    (fun x => by rw [isoCoeff_sub, norm_smul_id]; rfl) ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal htop).ge (hK z₁ hz₁)
  have hval : ∀ w, dB D ε r x₀ (r ^ 2 * w) (x₀ + r • EuclideanSpace.single 0 z₁) = a D ε w z₁ :=
    fun w => by
      rw [dB, dilz_add_smul hr, mul_div_cancel_left₀ _ hr2, bT, PiLp.single_eq_same]
  rw [Real.norm_eq_abs, ← hval σ, ← hval τ]
  exact key

/-- **Failure of higher Hölder regularity on `Ω`**, by Proposition 3.3. -/
theorem not_holder_dB (hΩ : IsOpen Ω) (hr : 0 < r) (hr1 : r ≤ 1)
    (hK : ∀ z₁ ∈ Ioo 0 π, x₀ + r • EuclideanSpace.single 0 z₁ ∈ Ω) (hε : 0 < ε) {α : ℝ}
    (hα : 1 / 2 < α) (hα1 : α < 1) :
    ¬ ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      eLpNorm (fun x => isoCoeff (dB D ε r x₀) t x - isoCoeff (dB D ε r x₀) s x) ∞
        (volume.restrict Ω) ≤ ENNReal.ofReal (C * |t - s| ^ α) := by
  rintro ⟨C, hC⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr2' : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hmem : ∀ w ∈ Icc (0 : ℝ) 1, r ^ 2 * w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨mul_nonneg hr2.le hw.1, (mul_le_of_le_one_left hw.1 hr2').trans hw.2⟩
  refine not_holder_Linfty D hε hα hα1 ⟨C * (r ^ 2) ^ α, fun τ hτ σ hσ => ?_⟩
  refine (eLpNorm_a_sub_le_isoCoeff D x₀ hΩ hr hK ε σ τ).trans
    ((hC _ (hmem τ hτ) _ (hmem σ hσ)).trans_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_pos hr2, Real.mul_rpow hr2.le (abs_nonneg _), mul_assoc]

end LionsC12
