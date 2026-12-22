module

public import LionsC12.Interval.Modes
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The block series in `V`, `V'` and `H`

The oscillatory part `v = ∑_j v_j`, `v_j = ∑_{m ≤ M_j} y_{j,m} p_{K_{j,m}}`, of the candidate
solution as a series of curves in `V = H¹₀((0,π);ℂ)`, and the series `∑_j ∂ₜv_j` in `V'` and `H`:

* `norm_vV_le`, `norm_vV'_le` — the block estimate of the proof of Lemma 4.1,
  `‖v_j‖_{C(ℝ;V)} + ‖∂ₜv_j‖_{C(ℝ;V')} ≤ Cε S_j ≤ Cε ℓ_j`;
* `summable_ℓ` — `∑_j ℓ_j < ∞`, so both series converge uniformly (Weierstrass);
* `continuous_tsum_of_disjoint` — a series of continuous functions of which at each time at most
  one is nonzero, with suprema tending to `0`, converges uniformly and has a continuous sum.  This
  is the convergence argument of the proof of Proposition 5.1.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate

variable (D : Cutoffs)

/-! ### Continuous curves on `[0,1]` -/

theorem memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : ContinuousOn F (Icc 0 1)) : MemLp F 2 (volume.restrict (Ioo 0 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hF
  refine MemLp.of_bound ((hF.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

theorem integrableOn_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] {F : ℝ → E}
    (hF : ContinuousOn F (Icc 0 1)) : IntegrableOn F (Ioo 0 1) :=
  (hF.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem integrableOn_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 1))) :
    IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioo 0 1) :=
  hg.norm.integrable_sq

/-! ### Series of functions with disjoint supports -/

/-- If at each `t` at most one of the continuous functions `F_j` is nonzero and
`sup_t ‖F_j(t)‖ ≤ c_j → 0`, then the partial sums of `∑_j F_j` converge uniformly:
`‖∑_{j ≥ N} F_j(t)‖ ≤ sup_{j ≥ N} c_j`. -/
theorem tendstoUniformly_sum_of_disjoint {X E : Type*} [NormedAddCommGroup E] {F : ℕ → X → E}
    {c : ℕ → ℝ} (hb : ∀ j t, ‖F j t‖ ≤ c j) (hc : Tendsto c atTop (𝓝 0))
    (hdisj : ∀ t, ∃ j, ∀ i, i ≠ j → F i t = 0) :
    TendstoUniformly (fun N t => ∑ j ∈ Finset.range N, F j t) (fun t => ∑' j, F j t) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.1 (hc.eventually_lt_const hδ))
  filter_upwards [eventually_ge_atTop N₀] with N hN t
  obtain ⟨j, hj⟩ := hdisj t
  rw [tsum_eq_single j hj, dist_eq_norm]
  by_cases hjN : j ∈ Finset.range N
  · rw [Finset.sum_eq_single_of_mem j hjN fun i _ hi => hj i hi, sub_self, norm_zero]
    exact hδ
  · rw [Finset.sum_eq_zero fun i hi => hj i fun h => hjN (h ▸ hi), sub_zero]
    exact (hb j t).trans_lt (hN₀ j (hN.trans (not_lt.1 fun h => hjN (Finset.mem_range.2 h))))

/-- The sum of such a series is continuous. -/
theorem continuous_tsum_of_disjoint {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {F : ℕ → X → E} {c : ℕ → ℝ} (hF : ∀ j, Continuous (F j)) (hb : ∀ j t, ‖F j t‖ ≤ c j)
    (hc : Tendsto c atTop (𝓝 0)) (hdisj : ∀ t, ∃ j, ∀ i, i ≠ j → F i t = 0) :
    Continuous fun t => ∑' j, F j t :=
  (tendstoUniformly_sum_of_disjoint hb hc hdisj).continuous
    (Eventually.of_forall fun _ => continuous_finsetSum _ fun j _ => hF j).frequently

/-- At each time at most one block is active. -/
theorem exists_active_block (t : ℝ) : ∃ j, ∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0 := by
  rcases mem_block_or_not t with ⟨j, hj⟩ | h
  · exact ⟨j, fun i hi => ⟨ηj_eq_zero_of_notMem D (notMem_I_of_mem_I hj hi),
      ηj'_eq_zero_of_notMem D (notMem_I_of_mem_I hj hi)⟩⟩
  · exact ⟨0, fun i _ => ⟨ηj_eq_zero_of_notMem D (h i), ηj'_eq_zero_of_notMem D (h i)⟩⟩

/-- `∑_j ℓ_j < ∞`. -/
theorem summable_ℓ : Summable ℓ := by
  refine Summable.of_nonneg_of_le ℓ_nonneg (fun j => ?_) summable_sqrt_M_mul_ℓ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [ℓ, M]
  · have h1 : (1 : ℝ) ≤ Real.sqrt (M j : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hj
    nlinarith [ℓ_nonneg j]

/-- `S_j ≤ ℓ_j / 15` for every `j` (both sides vanish for `j = 0`). -/
theorem S_le_ℓ (j : ℕ) : S j ≤ ℓ j / 15 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [S, M, ℓ]
  · exact S_le hj

/-! ### Real scalars and finite sums -/

theorem ofL2_sub' (h₁ h₂ : L2 Iπ) : ofL2 Iπ (h₁ - h₂) = ofL2 Iπ h₁ - ofL2 Iπ h₂ :=
  (ofHL (val Iπ)).map_sub h₁ h₂

theorem ofL2_add' (h₁ h₂ : L2 Iπ) : ofL2 Iπ (h₁ + h₂) = ofL2 Iπ h₁ + ofL2 Iπ h₂ :=
  (ofHL (val Iπ)).map_add h₁ h₂

/-- The embedding `H ↪ V'` as a real-linear continuous map. -/
def ofL2L : L2 Iπ →L[ℝ] Hm1 Iπ := (ofHL (val Iπ)).restrictScalars ℝ

theorem ofL2L_apply (h : L2 Iπ) : ofL2L h = ofL2 Iπ h := rfl

/-- The embedding `V ↪ H` as a real-linear continuous map. -/
def valL : H10 Iπ →L[ℝ] L2 Iπ := (val Iπ).restrictScalars ℝ

theorem valL_apply (v : H10 Iπ) : valL v = val Iπ v := rfl

/-- The weak derivative `V → H` as a real-linear continuous map. -/
def dxL : H10 Iπ →L[ℝ] L2 Iπ := (dx Iπ).restrictScalars ℝ

theorem dxL_apply (v : H10 Iπ) : dxL v = dx Iπ v := rfl

theorem ofL2_real_smul (r : ℝ) (h : L2 Iπ) : ofL2 Iπ (r • h) = r • ofL2 Iπ h :=
  ofL2L.map_smul r h

theorem toL2c_real_smul (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    toL2c (fun x => c * g x) (continuous_const.mul hg) = c • toL2c g hg := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c (toL2c g hg)]
  exact toL2c_smul c hg

theorem toL2c_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {g : ι → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i)) :
    toL2c (fun x => ∑ i ∈ s, c i * g i x)
        (continuous_finsetSum _ fun i _ => continuous_const.mul (hg i))
      = ∑ i ∈ s, c i • toL2c (g i) (hg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using toL2c_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have := toL2c_add (g := fun x => c i * g i x) (h := fun x => ∑ i ∈ s, c i * g i x)
      (continuous_const.mul (hg i))
      (continuous_finsetSum s fun i _ => continuous_const.mul (hg i))
    rw [this, toL2c_real_smul, ih]

/-! ### The blocks -/

theorem two_lt_K_of_mem {j m : ℕ} (hm : m ∈ Finset.Icc 1 (M j)) : 2 < K j m := by
  have h := Finset.mem_Icc.1 hm
  exact two_lt_K (h.1.trans h.2) h.1

/-- The block `v_j(t) = ∑_{m ≤ M_j} y_{j,m}(t) p_{K_{j,m}} ∈ V`. -/
def vV (ε : ℝ) (j : ℕ) (t : ℝ) : H10 Iπ :=
  ∑ m ∈ Finset.Icc 1 (M j), y D ε j m t • pV (K j m)

/-- The block `∂ₜv_j(t) = ∑_{m ≤ M_j} y_{j,m}'(t) p_{K_{j,m}} ∈ H`. -/
def vtH (ε : ℝ) (j : ℕ) (t : ℝ) : L2 Iπ :=
  ∑ m ∈ Finset.Icc 1 (M j), y' D ε j m t • toL2c (p (K j m)) (continuous_p _)

/-- The block `∂ₜv_j(t) ∈ V'`. -/
def vV' (ε : ℝ) (j : ℕ) (t : ℝ) : Hm1 Iπ := ofL2 Iπ (vtH D ε j t)

theorem vV'_eq_sum (ε : ℝ) (j : ℕ) (t : ℝ) :
    vV' D ε j t
      = ∑ m ∈ Finset.Icc 1 (M j), y' D ε j m t • ofL2 Iπ (toL2c (p (K j m)) (continuous_p _)) := by
  rw [vV', ← ofL2L_apply, vtH, map_sum]
  exact Finset.sum_congr rfl fun m _ => ofL2L.map_smul _ _

theorem continuous_vV (ε : ℝ) (j : ℕ) : Continuous (vV D ε j) :=
  continuous_finsetSum _ fun m _ =>
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_y D ε j m t).continuousAt).smul
      continuous_const

theorem continuous_vtH (ε : ℝ) (j : ℕ) : Continuous (vtH D ε j) :=
  continuous_finsetSum _ fun m _ => (continuous_y' D ε j m).smul continuous_const

theorem continuous_vV' (ε : ℝ) (j : ℕ) : Continuous (vV' D ε j) :=
  ofL2L.continuous.comp (continuous_vtH D ε j)

/-- Each zero-extended block is differentiable in time, as a map into `H`. -/
theorem hasDerivAt_val_vV (ε : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s => val Iπ (vV D ε j s)) (vtH D ε j t) t := by
  have h : HasDerivAt (fun s => ∑ m ∈ Finset.Icc 1 (M j),
      y D ε j m s • toL2c (p (K j m)) (continuous_p _)) (vtH D ε j t) t :=
    HasDerivAt.fun_sum fun m _ => (hasDerivAt_y D ε j m t).smul_const _
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change valL (vV D ε j s) = _
  rw [vV, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, valL_apply, val_pV]

/-- Each zero-extended block is differentiable in time, as a map into `V'`. -/
theorem hasDerivAt_ofH10_vV (ε : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ofH10 Iπ (vV D ε j s)) (vV' D ε j t) t :=
  ofL2L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_val_vV D ε j t)

theorem vV_eq_zero (ε : ℝ) {j : ℕ} {t : ℝ} (h : ηj D j t = 0) : vV D ε j t = 0 :=
  Finset.sum_eq_zero fun m _ => by simp [y, h]

theorem vtH_eq_zero (ε : ℝ) {j : ℕ} {t : ℝ} (h : ηj D j t = 0) (h' : ηj' D j t = 0) :
    vtH D ε j t = 0 :=
  Finset.sum_eq_zero fun m _ => by simp [y', h, h']

theorem vV'_eq_zero (ε : ℝ) {j : ℕ} {t : ℝ} (h : ηj D j t = 0) (h' : ηj' D j t = 0) :
    vV' D ε j t = 0 := by
  rw [vV', vtH_eq_zero D ε h h', ← ofL2L_apply, map_zero]

/-! ### The block estimates -/

/-- `‖p_K‖_V ≤ 2K`. -/
theorem norm_pV_le {K : ℕ} (hK : 2 < K) : ‖pV K‖ ≤ 2 * K := by
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_H10, val_pV, dx_pV, norm_toL2c_sq, norm_toL2c_sq, normSq_p hK, normSq_p' hK]
  nlinarith [pi_le_four, pi_pos]

/-- `‖v_j‖_{C(ℝ;V)} ≤ 2ε S_j ≤ ε ℓ_j`. -/
theorem norm_vV_le {ε : ℝ} (hε0 : 0 ≤ ε) (j : ℕ) (t : ℝ) : ‖vV D ε j t‖ ≤ ε * ℓ j := by
  have h1 : ‖vV D ε j t‖ ≤ ∑ m ∈ Finset.Icc 1 (M j), 2 * ε * ((K j m : ℝ))⁻¹ := by
    refine norm_sum_le_of_le _ fun m hm => ?_
    have hK := two_lt_K_of_mem hm
    have hK0 : (0 : ℝ) < K j m := by exact_mod_cast (show 0 < K j m by omega)
    have hj : 1 ≤ j := (Finset.mem_Icc.1 hm).1.trans (Finset.mem_Icc.1 hm).2
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ ε / (K j m : ℝ) ^ 2 * (2 * K j m) :=
          mul_le_mul (abs_y_le D hε0 hj m t) (norm_pV_le hK) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  rw [← Finset.mul_sum] at h1
  change _ ≤ 2 * ε * S j at h1
  nlinarith [S_le_ℓ j, ℓ_nonneg j, mul_nonneg hε0 (ℓ_nonneg j),
    mul_le_mul_of_nonneg_left (S_le_ℓ j) hε0]

/-- `‖∂ₜv_j‖_{C(ℝ;V')} ≤ 6ε(C_η+1) S_j ≤ ε(C_η+1) ℓ_j`. -/
theorem norm_vV'_le {ε : ℝ} (hε0 : 0 ≤ ε) (j : ℕ) (t : ℝ) :
    ‖vV' D ε j t‖ ≤ ε * (D.Cη + 1) * ℓ j := by
  have hC : 0 ≤ ε * (D.Cη + 1) := mul_nonneg hε0 (by have := D.Cη_nonneg; linarith)
  have h1 : ‖vV' D ε j t‖ ≤ ∑ m ∈ Finset.Icc 1 (M j), 6 * (ε * (D.Cη + 1)) * ((K j m : ℝ))⁻¹ := by
    rw [vV'_eq_sum]
    refine norm_sum_le_of_le _ fun m hm => ?_
    have hj : 1 ≤ j := (Finset.mem_Icc.1 hm).1.trans (Finset.mem_Icc.1 hm).2
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ ε * (D.Cη + 1) * (6 / (K j m : ℝ)) :=
          mul_le_mul (abs_y'_le D hε0 hj m t) (norm_p_Hm1_le (two_lt_K_of_mem hm)) (norm_nonneg _) hC
      _ = _ := by ring
  rw [← Finset.mul_sum] at h1
  change _ ≤ 6 * (ε * (D.Cη + 1)) * S j at h1
  nlinarith [mul_nonneg hC (ℓ_nonneg j), mul_le_mul_of_nonneg_left (S_le_ℓ j) hC]

theorem summable_vV {ε : ℝ} (hε0 : 0 ≤ ε) (t : ℝ) : Summable fun j => vV D ε j t :=
  Summable.of_norm_bounded (summable_ℓ.mul_left ε) fun j => norm_vV_le D hε0 j t

theorem summable_vV' {ε : ℝ} (hε0 : 0 ≤ ε) (t : ℝ) : Summable fun j => vV' D ε j t :=
  Summable.of_norm_bounded (summable_ℓ.mul_left (ε * (D.Cη + 1))) fun j => norm_vV'_le D hε0 j t

/-! ### Curves in `H` given by jointly continuous functions -/

/-- A jointly continuous real function of `(t,x)` is continuous as a curve in `H`. -/
theorem continuous_toL2c_of_joint {g : ℝ → ℝ → ℝ} (hg : Continuous fun q : ℝ × ℝ => g q.1 q.2) :
    Continuous fun t => toL2c (g t) (hg.comp (Continuous.prodMk_right t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_normSq_sub_of_continuous _ hg t).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun s => ?_
  rw [← toL2c_sub, norm_toL2c]

/-- `‖g‖_H ≤ 2 sup |g|`. -/
theorem norm_toL2c_le_of_abs_le {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (h : ∀ x, |g x| ≤ C) :
    ‖toL2c g hg‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have h1 := normSq_le_of_bound hg hC fun x _ => h x
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_toL2c_sq]
  nlinarith [pi_le_four, sq_nonneg C]

end LionsC12
