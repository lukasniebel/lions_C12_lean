module

public import LionsC12.Interval.Series

/-!
# Lemma 4.1 in the paper's spaces: `u ∈ C([0,1];V) ∩ C¹([0,1];V') ∩ W^{1,1}(0,1;H)`

The candidate solution `u = ρφ + ∑_j v_j` as a curve in `V = H¹₀((0,π);ℂ)` (`uV`), with

* `continuous_uV` — `u ∈ C(ℝ;V)`: the series `∑_j v_j` converges uniformly in `V`;
* `hasDerivAt_ofH10_uV`, `continuous_uV'` — `u ∈ C¹(ℝ;V')`, with derivative
  `u' = ρ'φ + ∑_j ∂ₜv_j`: the series `∑_j ∂ₜv_j` converges uniformly in `V'`, so that `∑_j v_j`
  may be differentiated term by term;
* `integrableOn_utH`, `hasWeakDeriv_val_uV` — `u ∈ W^{1,1}(0,1;H)`: `∂ₜu ∈ L¹(0,1;H)`, and
  since `∂ₜu` is the derivative of `u` in `V'` and `H ↪ V'` is injective, it is the
  distributional derivative of `u` in `H`;
* `uV_zero` — `u(0) = 0`;
* `not_memLp_utH` — `∂ₜu ∉ L²(0,1;H)`.

The real functions `u`, `∂ₓu`, `∂ₜu` of `(t,x)` of `LionsC12.Construction.Defs` represent `uV`,
`∂ₓuV` and `utH` (`val_uV`, `dx_uV`, `utH`).
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate

variable (D : Cutoffs)

/-! ### Representation of the blocks by real functions -/

theorem continuous_vblock_x (ε : ℝ) (j : ℕ) (t : ℝ) : Continuous fun x => vblock D ε j t x :=
  Continuous.uncurry_left (f := vblock D ε j) t (continuous_vblock D ε j)

theorem continuous_vxblock_x (ε : ℝ) (j : ℕ) (t : ℝ) : Continuous fun x => vxblock D ε j t x :=
  Continuous.uncurry_left (f := vxblock D ε j) t (continuous_vxblock D ε j)

theorem val_vV (ε : ℝ) (j : ℕ) (t : ℝ) :
    val Iπ (vV D ε j t) = toL2c (vblock D ε j t) (continuous_vblock_x D ε j t) := by
  have h : toL2c (vblock D ε j t) (continuous_vblock_x D ε j t)
      = ∑ m ∈ Finset.Icc 1 (M j), y D ε j m t • toL2c (p (K j m)) (continuous_p _) := by
    rw [← toL2c_sum]; rfl
  rw [h, ← valL_apply, vV, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, valL_apply, val_pV]

theorem dx_vV (ε : ℝ) (j : ℕ) (t : ℝ) :
    dx Iπ (vV D ε j t) = toL2c (vxblock D ε j t) (continuous_vxblock_x D ε j t) := by
  have h : toL2c (vxblock D ε j t) (continuous_vxblock_x D ε j t)
      = ∑ m ∈ Finset.Icc 1 (M j), y D ε j m t • toL2c (p' (K j m)) (continuous_p' _) := by
    rw [← toL2c_sum]; rfl
  rw [h, ← dxL_apply, vV, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, dxL_apply, dx_pV]

theorem vtH_eq_toL2c (ε : ℝ) (j : ℕ) (t : ℝ) :
    vtH D ε j t = toL2c (vtblock D ε j t) (continuous_vtblock_x D ε j t) := by
  rw [vtH, ← toL2c_sum]
  rfl

theorem val_φV : val Iπ φV = toL2c φ continuous_φ := val_ofC1Z _

theorem dx_φV : dx Iπ φV = toL2c φ' isC1Vanish_φ.cont' := dx_ofC1Z _

/-! ### The solution in `V` -/

/-- The candidate solution `u(t) = ρ(t)φ + ∑_j v_j(t) ∈ V = H¹₀((0,π);ℂ)`. -/
def uV (ε t : ℝ) : H10 Iπ := D.ρ t • φV + ∑' j, vV D ε j t

theorem val_uV (ε t : ℝ) : val Iπ (uV D ε t) = toL2c (u D ε t) (continuous_u_x D ε t) := by
  obtain ⟨j, hj⟩ := exists_active_block D t
  rw [uV, tsum_eq_single j fun i hi => vV_eq_zero D ε (hj i hi).1, map_add, val_vV,
    ← valL_apply (D.ρ t • φV), map_smul, valL_apply, val_φV, ← toL2c_real_smul, ← toL2c_add]
  exact toL2c_congr _ _ fun x _ => by rw [u, v_eq_block' D ε fun i hi => (hj i hi).1]

theorem dx_uV (ε t : ℝ) : dx Iπ (uV D ε t) = toL2c (ux D ε t) (continuous_ux_x D ε t) := by
  obtain ⟨j, hj⟩ := exists_active_block D t
  rw [uV, tsum_eq_single j fun i hi => vV_eq_zero D ε (hj i hi).1, map_add, dx_vV,
    ← dxL_apply (D.ρ t • φV), map_smul, dxL_apply, dx_φV, ← toL2c_real_smul, ← toL2c_add]
  exact toL2c_congr _ _ fun x _ => by rw [ux, vx_eq_block' D ε fun i hi => (hj i hi).1]

theorem uV_zero (ε : ℝ) : uV D ε 0 = 0 := by
  have h0 : (0 : ℝ) ∉ Ioo (1 / 8 : ℝ) (7 / 8) := by norm_num
  have hρ : D.ρ 0 = 0 := by
    by_contra h; exact h0 (D.ρ_supp 0 h)
  rw [uV, hρ, zero_smul, zero_add]
  have : ∀ j, vV D ε j 0 = 0 := fun j =>
    vV_eq_zero D ε (ηj_eq_zero_of_notMem D (notMem_I_of_time h0 j))
  simp [this]

/-- **`u ∈ C(ℝ;V)`**: the series `∑_j v_j` converges uniformly in `V`, since
`‖v_j‖_{C(ℝ;V)} ≤ ε ℓ_j` and `∑_j ℓ_j < ∞`. -/
theorem continuous_uV {ε : ℝ} (hε0 : 0 ≤ ε) : Continuous (uV D ε) :=
  ((continuous_ρ D).smul continuous_const).add
    (continuous_tsum (continuous_vV D ε) (summable_ℓ.mul_left ε) fun j t => norm_vV_le D hε0 j t)

/-! ### `u ∈ C¹(ℝ;V')` -/

/-- The derivative `∂ₜu(t) ∈ H`. -/
def utH (ε t : ℝ) : L2 Iπ := toL2c (ut D ε t) (continuous_ut_x D ε t)

/-- The derivative `u'(t) = ∂ₜu(t) ∈ H ⊂ V'`. -/
def uV' (ε t : ℝ) : Hm1 Iπ := ofL2 Iπ (utH D ε t)

theorem hasSum_vtH (ε t : ℝ) :
    HasSum (fun j => vtH D ε j t) (utH D ε t - D.ρ' t • toL2c φ continuous_φ) := by
  obtain ⟨j, hj⟩ := exists_active_block D t
  have h : utH D ε t - D.ρ' t • toL2c φ continuous_φ = vtH D ε j t := by
    rw [sub_eq_iff_eq_add', utH, vtH_eq_toL2c, ← toL2c_real_smul, ← toL2c_add]
    exact toL2c_congr _ _ fun x _ => by rw [ut, vt_eq_block' D ε hj]
  rw [h]
  exact hasSum_single j fun i hi => vtH_eq_zero D ε (hj i hi).1 (hj i hi).2

/-- `u' = ρ'φ + ∑_j ∂ₜv_j` in `V'`. -/
theorem uV'_eq_tsum (ε t : ℝ) :
    uV' D ε t = D.ρ' t • ofH10 Iπ φV + ∑' j, vV' D ε j t := by
  have h := (ofL2L.hasSum (hasSum_vtH D ε t)).tsum_eq
  change ∑' j, vV' D ε j t = _ at h
  rw [h, map_sub, map_smul, uV', ofH10, val_φV, ofL2L_apply, ofL2L_apply, add_sub_cancel]

/-- **`u' ∈ C(ℝ;V')`**: the series `∑_j ∂ₜv_j` converges uniformly in `V'`. -/
theorem continuous_uV' {ε : ℝ} (hε0 : 0 ≤ ε) : Continuous (uV' D ε) := by
  have h : Continuous fun t => D.ρ' t • ofH10 Iπ φV + ∑' j, vV' D ε j t :=
    (D.ρ'_continuous.smul continuous_const).add
      (continuous_tsum (continuous_vV' D ε) (summable_ℓ.mul_left (ε * (D.Cη + 1)))
        fun j t => norm_vV'_le D hε0 j t)
  exact h.congr fun t => (uV'_eq_tsum D ε t).symm

/-- **`u ∈ C¹(ℝ;V')`**: the series of the derivatives converges uniformly in `V'`, so `∑_j v_j`
may be differentiated term by term. -/
theorem hasDerivAt_ofH10_uV {ε : ℝ} (hε0 : 0 ≤ ε) (t : ℝ) :
    HasDerivAt (fun s => ofH10 Iπ (uV D ε s)) (uV' D ε t) t := by
  have hv : HasDerivAt (fun s => ∑' j, ofH10 Iπ (vV D ε j s)) (∑' j, vV' D ε j t) t :=
    hasDerivAt_tsum (summable_ℓ.mul_left (ε * (D.Cη + 1))) (hasDerivAt_ofH10_vV D ε)
      (fun j s => norm_vV'_le D hε0 j s)
      ((summable_vV D hε0 t).map (ofL2L.comp valL) (ofL2L.comp valL).continuous) t
  have hρ : HasDerivAt (fun s => ofH10 Iπ (D.ρ s • φV)) (D.ρ' t • ofH10 Iπ φV) t := by
    have h1 : HasDerivAt (fun s => D.ρ s • φV) (D.ρ' t • φV) t :=
      (D.ρ_hasDerivAt t).smul_const _
    have h2 := (ofL2L.comp valL).hasFDerivAt.comp_hasDerivAt t h1
    rwa [map_smul] at h2
  rw [uV'_eq_tsum]
  refine (hρ.add hv).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change (ofL2L.comp valL) (uV D ε s) = (ofL2L.comp valL) (D.ρ s • φV) + ∑' j, _
  rw [uV, map_add, (ofL2L.comp valL).map_tsum (summable_vV D hε0 s)]
  rfl

theorem hasWeakDeriv_ofH10_uV {ε : ℝ} (hε0 : 0 ≤ ε) :
    HasWeakDeriv (fun t => ofH10 Iπ (uV D ε t)) (uV' D ε) :=
  hasWeakDeriv_of_hasDerivAt_off_countable Set.countable_empty
    (fun t _ => (hasDerivAt_ofH10_uV D hε0 t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_ofH10_uV D hε0 t)
    (integrableOn_of_continuousOn_Icc (continuous_uV' D hε0).continuousOn)

/-! ### `u ∈ W^{1,1}(0,1;H)` -/

theorem norm_utH (ε t : ℝ) : ‖utH D ε t‖ = Real.sqrt (utNormSq D ε t) := norm_toL2c _

theorem aestronglyMeasurable_utH (ε : ℝ) :
    AEStronglyMeasurable (utH D ε) (volume.restrict (Ioo 0 1)) := by
  have h : ∀ N : ℕ, Continuous fun t => D.ρ' t • toL2c φ continuous_φ
      + ∑ j ∈ Finset.range N, vtH D ε j t := fun N =>
    (D.ρ'_continuous.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      continuous_vtH D ε j)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (h N).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have := (hasSum_vtH D ε t).tendsto_sum_nat.const_add (D.ρ' t • toL2c φ continuous_φ)
  rwa [add_sub_cancel] at this

/-- `∂ₜu ∈ L¹(0,1;H)`: `‖∂ₜv_j‖_{L¹(I_j;H)} ≤ Cε ℓ_j √M_j`, and `∑_j ℓ_j √M_j < ∞`
(`integrableOn_sqrt_utNormSq`). -/
theorem integrableOn_utH {ε : ℝ} (hε0 : 0 ≤ ε) : IntegrableOn (utH D ε) (Ioo 0 1) := by
  have hint := (integrableOn_sqrt_utNormSq D hε0).mono_set Ioo_subset_Icc_self
  refine Integrable.mono' hint (aestronglyMeasurable_utH D ε) (Eventually.of_forall fun t => ?_)
  rw [norm_utH]

/-- **`u ∈ W^{1,1}(0,1;H)`**: `∂ₜu ∈ L¹(0,1;H)` is already the distributional derivative of `u`
in `V'`, and `H ↪ V'` is injective. -/
theorem hasWeakDeriv_val_uV {ε : ℝ} (hε0 : 0 ≤ ε) :
    HasWeakDeriv (fun t => val Iπ (uV D ε t)) (utH D ε) :=
  HasWeakDeriv.of_map ofL2L (ofL2_injective isOpen_Ioo) (hasWeakDeriv_ofH10_uV D hε0)
    (integrableOn_of_continuousOn_Icc
      ((val Iπ).continuous.comp (continuous_uV D hε0)).continuousOn)
    (integrableOn_utH D hε0)

/-! ### `∂ₜu ∉ L²(0,1;H)` -/

/-- **`∂ₜu ∉ L²(0,1;H)`** (`lintegral_utNormSq_eq_top`: the lower bound on the middle thirds
`J_j` of the blocks). -/
theorem not_memLp_utH {ε : ℝ} (hε0 : 0 < ε) :
    ¬ MemLp (utH D ε) 2 (volume.restrict (Ioo 0 1)) := by
  intro h
  have h1 := integrableOn_norm_sq_of_memLp h
  have h2 : IntegrableOn (utNormSq D ε) (Ioo 0 1) :=
    h1.congr_fun (fun t _ => by simp only [utH, norm_toL2c_sq, utNormSq]) measurableSet_Ioo
  exact not_integrableOn_utNormSq D hε0.ne'
    (by rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact h2)

end LionsC12
