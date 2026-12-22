module

public import LionsC12.Endpoint.Literature
public import LionsC12.Endpoint.Smallness
public import LionsC12.Endpoint.BV
public import LionsC12.Endpoint.Dini
public import LionsC12.Endpoint.Gagliardo
public import LionsC12.Interval.Dual
public import LionsC12.Interval.MaxRegSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Corollary 7.1 by the paper's argument

The paper derives Corollary 7.1 from Theorem 1.1 and four theorems of the literature: each of the
hypotheses (i)–(iv) would give maximal `L²`-regularity in `H`, which fails for `𝔞`.  This file
carries out that argument.  The four theorems are explicit hypotheses (`DierTheorem`,
`HaakOuhabazTheorem`, `AchacheOuhabazTheorem`, `AuscherEgertTheorem` of
`LionsC12.Endpoint.Literature`); everything else is proved.

* `AOp D ε t` — the operator `𝒜(t) : V → V'`, with
  `‖𝒜(t) − 𝒜(s)‖_{L(V,V')} ≤ ‖𝔞(t) − 𝔞(s)‖_X` (`norm_AOp_sub_le`);
* `not_hasMaxReg` — maximal `L²`-regularity in `H` fails for `𝔞` (Theorem 1.1);
* `isSymmFormPath_AOp` — the forms are symmetric, uniformly bounded and coercive (Poincaré);
* the reductions from the coefficient to the forms: `hasFormBV_of_coeff` with
  `G(t) = Var_X(𝔞; [0,t])`, `hasDiniModulus_of_coeff`, `isPiecewiseHhalf_AOp_of_coeff`;
* the side conditions of Achache–Ouhabaz: `isSelfAdjoint_AH`, `uniformKato_AOp`,
  `isLocallySmall_AOp`;
* `endpoint_exclusions_of_cited_theorems` — **Corollary 7.1**, from the four theorems.

The same conclusions are proved without the four theorems, directly from the construction, in
`LionsC12.Endpoint.Main`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

variable (D : Cutoffs)

/-! ### The operators `𝒜(t) : V → V'` -/

/-- The operator `𝒜(t) : V → V'`, `⟨𝒜(t)v, w⟩ = ∫₀^π 𝔞(t,x) ∂ₓv conj(∂ₓw) dx`, of the
construction. -/
def AOp (ε t : ℝ) : H10 Iπ →L[ℂ] Hm1 Iπ :=
  (ofHL (dx Iπ)).comp ((mulCLM (a D ε t) (continuous_a_x D ε t)).comp (dx Iπ))

theorem AOp_apply (ε t : ℝ) (v w : H10 Iπ) : AOp D ε t v w = form Iπ (a D ε) t v w := by
  change ⟪dx Iπ w, mulL2 (a D ε t) (continuous_a_x D ε t) (dx Iπ v)⟫_ℂ = _
  rw [inner_L2_eq, form]
  refine integral_congr_ae ?_
  filter_upwards [coe_mulL2 (continuous_a_x D ε t) (dx Iπ v)] with x hx
  rw [hx]
  ring

/-- **`‖𝒜(t) − 𝒜(s)‖_{L(V,V')} ≤ ‖𝔞(t) − 𝔞(s)‖_X`**, `X = L^∞(0,π)`. -/
theorem norm_AOp_sub_le (ε t s : ℝ) : ‖AOp D ε t - AOp D ε s‖ ≤ ‖aX D ε t - aX D ε s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [sub_apply, sub_apply, AOp_apply, AOp_apply, norm_aX_sub]
  exact norm_form_sub_le_eLpNorm (isBoundedCoeff_a_abs D ε t) (isBoundedCoeff_a_abs D ε s) v w

/-- The supremum `formOpDist` is the operator norm of `𝒜(t) − 𝒜(s)`. -/
theorem enorm_AOp_sub (ε t s : ℝ) :
    ‖AOp D ε t - AOp D ε s‖ₑ = formOpDist (Ioo 0 π) (a D ε) t s := by
  refine le_antisymm ?_ ?_
  · rw [formOpDist_a_eq_edist, ← ofReal_norm, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (norm_AOp_sub_le D ε t s)
  · rw [← ofReal_norm]
    refine formOpDist_le_ofReal fun v w => ?_
    rw [← AOp_apply, ← AOp_apply]
    exact (ContinuousLinearMap.le_opNorm ((AOp D ε t - AOp D ε s) v) w).trans
      (by gcongr; exact (AOp D ε t - AOp D ε s).le_opNorm v)

theorem norm_aX_sub_le {ε : ℝ} (hε : 0 ≤ ε) (t s : ℝ) :
    ‖aX D ε t - aX D ε s‖ ≤ 2 * ε * Cβ D * |t - s| ^ (1 / 2 : ℝ) := by
  rw [norm_aX_sub]
  exact ENNReal.toReal_le_of_le_ofReal (by have := Cβ_nonneg D; positivity)
    (eLpNorm_a_sub_le D hε s t)

theorem continuous_AOp {ε : ℝ} (hε : 0 ≤ ε) : Continuous (AOp D ε) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine (tendsto_iff_norm_sub_tendsto_zero (E := H10 Iπ →L[ℂ] Hm1 Iπ)).2 ?_
  have h0 : Tendsto (fun s => 2 * ε * Cβ D * |s - t| ^ (1 / 2 : ℝ)) (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => 2 * ε * Cβ D * |s - t| ^ (1 / 2 : ℝ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ => Or.inr (by norm_num))
    simpa using hc.tendsto t
  exact squeeze_zero (fun s => norm_nonneg (AOp D ε s - AOp D ε t))
    (fun s => (norm_AOp_sub_le D ε s t).trans (norm_aX_sub_le D hε s t)) h0

/-! ### Theorem 1.1: maximal regularity fails -/

/-- **Maximal `L²`-regularity in `H` fails for `𝔞`** (Theorem 1.1): with the forcing `f` of the
construction, the unique Lions solution `u` has no `L²(0,1;H)`-valued time derivative. -/
theorem not_hasMaxReg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ HasMaxReg (val Iπ) (form Iπ (a D ε)) := by
  intro h
  obtain ⟨w, hw, G, hG, hder⟩ := h (fH D ε) (memLp_fH D hε0.le)
  have hwu := eq_uV_of_isLionsSolution D hε0.le hε1 hw
  refine not_exists_L2_rep_uV' D hε0 ⟨G, hG, ?_⟩
  have hder' : HasWeakDeriv (fun t => ofH10 Iπ (w t)) (fun t => ofL2 Iπ (G t)) := hder
  have hae := HasWeakDeriv.ae_eq (hasWeakDeriv_ofH10_uV D hε0.le) hder'
    (hwu.mono fun t ht => by simp only [ht])
    (integrableOn_of_continuousOn_Icc (continuous_uV' D hε0.le).continuousOn)
    (((ofHL (val Iπ)).comp_memLp' hG).integrable one_le_two)
  exact hae

/-! ### The standing hypotheses -/

/-- The forms `𝔞(t)` are symmetric, bounded by `481/480` and, by Poincaré's inequality, coercive
on `V = H¹₀(0,π)` with the graph norm, uniformly in `t`. -/
theorem isSymmFormPath_AOp {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsSymmFormPath (AOp D ε) (481 / 480) (479 / 480 / (1 + π ^ 2)) where
  measurable v w := by
    have hc : Continuous fun t => AOp D ε t v w :=
      (ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) w).continuous.comp
        ((continuous_AOp D hε0).clm_apply continuous_const)
    exact hc.aestronglyMeasurable
  bound t _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [AOp_apply]
    exact norm_form_a_le D hε0 hε1 t v w
  coercive t _ :=
    { symm := fun v w => by
        rw [AOp_apply, AOp_apply, form, form, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
        ring
      pos := by positivity
      coercive := fun v => by
        rw [AOp_apply]
        refine le_trans ?_ (form_self_re_equiv D hε0 hε1 t v).1
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
        gcongr
        rw [mul_comm]
        exact norm_sq_H10_le v }

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- `H = L²((0,π);ℂ)` is separable. -/
instance : TopologicalSpace.SeparableSpace (L2 Iπ) := inferInstance

/-- `V = H¹₀((0,π);ℂ)` is separable. -/
instance : TopologicalSpace.SeparableSpace (H10 Iπ) := by
  have h1 : SecondCountableTopology (WithLp 2 (L2 Iπ × L2 Iπ)) :=
    (WithLp.homeomorphProd 2 (L2 Iπ) (L2 Iπ)).secondCountableTopology
  have h2 : SecondCountableTopology (H10Graph Iπ) := inferInstance
  exact inferInstanceAs (TopologicalSpace.SeparableSpace (H10Graph Iπ))

/-! ### From the coefficient to the forms -/

/-- If `𝔞 ∈ BV([0,1];X)`, the forms have bounded variation in Dier's sense, with
`G(t) = Var_X(𝔞; [0,t])`: `|𝔞(t)[v,w] − 𝔞(s)[v,w]| ≤ (G(t) − G(s)) ‖v‖_V ‖w‖_V`. -/
theorem hasFormBV_of_coeff {ε : ℝ} (h : BoundedVariationOn (aX D ε) (Icc 0 1)) :
    HasFormBV (AOp D ε) := by
  have hloc : LocallyBoundedVariationOn (aX D ε) (Icc 0 1) := h.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨variationOnFromTo (aX D ε) (Icc 0 1) 0, variationOnFromTo.monotoneOn hloc h0,
    fun s t hs hst ht v w => ?_⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  have hG : ‖aX D ε t - aX D ε s‖ ≤ variationOnFromTo (aX D ε) (Icc 0 1) 0 t
      - variationOnFromTo (aX D ε) (Icc 0 1) 0 s := by
    rw [variationOnFromTo.sub_right hloc h0 htI hsI, variationOnFromTo.eq_of_le _ _ hst,
      ← dist_eq_norm, dist_edist]
    exact ENNReal.toReal_mono (hloc s t hsI htI)
      (eVariationOn.edist_le _ ⟨htI, hst, le_rfl⟩ ⟨hsI, le_rfl, hst⟩)
  calc ‖AOp D ε t v w - AOp D ε s v w‖ = ‖(AOp D ε t - AOp D ε s) v w‖ := rfl
    _ ≤ ‖AOp D ε t - AOp D ε s‖ * ‖v‖ * ‖w‖ := (ContinuousLinearMap.le_opNorm _ w).trans
        (by gcongr; exact ContinuousLinearMap.le_opNorm _ v)
    _ ≤ _ := by gcongr; exact (norm_AOp_sub_le D ε t s).trans hG

/-- A Dini modulus for the coefficient path is one for the forms. -/
theorem hasDiniModulus_of_coeff {ε : ℝ} {ω : ℝ → ℝ} (hω : IsDiniModulus ω)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖aX D ε t - aX D ε s‖ ≤ ω |t - s|) :
    HasDiniModulus (AOp D ε) := by
  refine ⟨ω, hω, fun s hs t ht v w => ?_⟩
  calc ‖AOp D ε t v w - AOp D ε s v w‖ = ‖(AOp D ε t - AOp D ε s) v w‖ := rfl
    _ ≤ ‖AOp D ε t - AOp D ε s‖ * ‖v‖ * ‖w‖ := (ContinuousLinearMap.le_opNorm _ w).trans
        (by gcongr; exact ContinuousLinearMap.le_opNorm _ v)
    _ ≤ _ := by gcongr; exact (norm_AOp_sub_le D ε t s).trans (h s hs t ht)

/-- If `𝔞 : [0,1] → X` is piecewise `H^{1/2}`, so is `𝒜 : [0,1] → L(V,V')`. -/
theorem isPiecewiseHhalf_AOp_of_coeff {ε : ℝ} (hε : 0 ≤ ε) (h : IsPiecewiseHhalf (aX D ε)) :
    IsPiecewiseHhalf (AOp D ε) := by
  obtain ⟨N, u, hu, hk⟩ := h
  refine ⟨N, u, hu, fun k => ⟨?_, lt_of_le_of_lt ?_ (hk k).seminorm_lt_top⟩⟩
  · have hsub : Ioo (u k.castSucc) (u k.succ) ⊆ Ioo 0 1 := by
      rw [← hu.zero, ← hu.last]
      exact Ioo_subset_Ioo (hu.strictMono.monotone (Fin.zero_le _))
        (hu.strictMono.monotone (Fin.le_last _))
    exact (memLp_of_continuousOn_Icc (E := H10 Iπ →L[ℂ] Hm1 Iπ)
      (continuous_AOp D hε).continuousOn).mono_measure (Measure.restrict_mono hsub le_rfl)
  · refine lintegral_mono fun t => lintegral_mono fun s => ?_
    have h1 : ‖AOp D ε t - AOp D ε s‖ₑ ≤ ‖aX D ε t - aX D ε s‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_AOp_sub_le D ε t s)
    simp only
    gcongr

/-! ### The side conditions of Achache and Ouhabaz -/

/-- The realisations `A_H(t)` of `𝒜(t)` in `H` are **positive and self-adjoint**. -/
theorem isSelfAdjoint_AH {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (realisation (val Iπ) (AOp D ε t)) ∧
      ∀ x : (realisation (val Iπ) (AOp D ε t)).domain,
        0 ≤ (⟪realisation (val Iπ) (AOp D ε t) x, (x : L2 Iπ)⟫_ℂ).re :=
  have h := (isSymmFormPath_AOp D hε0 hε1).coercive t ht
  ⟨h.isSelfAdjoint_realisation (val_injective isOpen_Ioo) (denseRange_val isOpen_Ioo),
    h.realisation_nonneg (val_injective isOpen_Ioo) (denseRange_val isOpen_Ioo)⟩

/-- **The uniform Kato square-root property** of the construction. -/
theorem uniformKato_AOp {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    UniformKato (val Iπ) (AOp D ε) :=
  (isSymmFormPath_AOp D hε0 hε1).uniformKato (val_injective isOpen_Ioo)
    (denseRange_val isOpen_Ioo)

/-- **Local smallness** (condition (2.1) of Achache and Ouhabaz) of the construction, on
sufficiently fine uniform partitions. -/
theorem isLocallySmall_AOp {ε : ℝ} (hε : 0 ≤ ε) : IsLocallySmall (AOp D ε) := by
  intro δ hδ
  obtain ⟨N, hN, hk⟩ := exists_partition_local_smallness D hε (half_pos hδ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨N, fun k => (k : ℕ) / (N : ℝ), ⟨fun i j hij => ?_, by simp, ?_⟩, fun k => ?_⟩
  · have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    gcongr
  · simp only [Fin.val_last]
    exact div_self hN'.ne'
  · refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ))
    have h := hk k k.isLt
    simp only [enorm_AOp_sub, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact h

/-! ### Corollary 7.1 -/

/-- **Corollary 7.1 (failure of the known sufficient hypotheses at the endpoint), by the paper's
argument.**  Let `0 < ε ≤ 1`, `𝔞 = a D ε`, `X = L^∞(0,π)`, `V = H¹₀(0,π)`.  Assume the theorems
of Dier, Haak–Ouhabaz, Achache–Ouhabaz and Auscher–Egert.  Then:

* **(i)** the forms do not have bounded variation in Dier's sense, and `𝔞 ∉ BV([0,1];X)`;
* **(ii)** there is no Dini modulus for the forms, and none for `‖𝔞(t) − 𝔞(s)‖_X`;
* **(iii)** neither `𝒜 : [0,1] → L(V,V')` nor `𝔞 : [0,1] → X` is piecewise `H^{1/2}`;
* **(iv)** `𝔞` fails the scale-invariant square condition of Auscher–Egert.

Each hypothesis would give maximal `L²`-regularity in `H`, contrary to Theorem 1.1
(`not_hasMaxReg`).  `LionsC12.endpoint_hypotheses_fail` proves the same conclusions without the
four theorems. -/
theorem endpoint_exclusions_of_cited_theorems (hDier : DierTheorem) (hHO : HaakOuhabazTheorem)
    (hAO : AchacheOuhabazTheorem) (hAE : AuscherEgertTheorem) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    (¬ HasFormBV (AOp D ε) ∧ ¬ BoundedVariationOn (aX D ε) (Icc 0 1)) ∧
    (¬ HasDiniModulus (AOp D ε) ∧ ¬ ∃ ω : ℝ → ℝ, IsDiniModulus ω ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖aX D ε t - aX D ε s‖ ≤ ω |t - s|) ∧
    (¬ IsPiecewiseHhalf (AOp D ε) ∧ ¬ IsPiecewiseHhalf (aX D ε)) ∧
    ¬ AuscherEgertCondition Iπ (a D ε) := by
  have hj := val_injective (U := Iπ) isOpen_Ioo
  have hd := denseRange_val (U := Iπ) isOpen_Ioo
  have hpath := isSymmFormPath_AOp D hε0.le hε1
  have hno : ¬ HasMaxReg (val Iπ) fun t v w => AOp D ε t v w := by
    simp only [AOp_apply]
    exact not_hasMaxReg D hε0 hε1
  have h1 : ¬ HasFormBV (AOp D ε) := fun h => hno (hDier _ _ _ _ _ _ hj hd hpath h)
  have h2 : ¬ HasDiniModulus (AOp D ε) := fun h => hno (hHO _ _ _ _ _ _ hj hd hpath h)
  have h3 : ¬ IsPiecewiseHhalf (AOp D ε) := fun h => hno (hAO _ _ _ _ _ _ hj hd hpath
    (uniformKato_AOp D hε0.le hε1) (isLocallySmall_AOp D hε0.le) h)
  refine ⟨⟨h1, fun h => h1 (hasFormBV_of_coeff D h)⟩,
    ⟨h2, fun ⟨ω, hω, h⟩ => h2 (hasDiniModulus_of_coeff D hω h)⟩,
    ⟨h3, fun h => h3 (isPiecewiseHhalf_AOp_of_coeff D hε0.le h)⟩, fun h => ?_⟩
  exact not_hasMaxReg D hε0 hε1 (hAE Iπ (a D ε) (479 / 480) (481 / 480) isOpen_Ioo
    (nonempty_Ioo.2 pi_pos) (by norm_num) (continuous_a D ε).measurable
    (fun t x => ⟨a_ge D hε0.le hε1 t x, a_le D hε0.le hε1 t x⟩) h)

end LionsC12
