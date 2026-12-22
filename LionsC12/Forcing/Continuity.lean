module

public import LionsC12.Construction.Defs
public import LionsC12.Coefficient.Blocks
public import LionsC12.Coefficient.Support
public import LionsC12.Modes.Trig
public import LionsC12.Solution.Basic
public import LionsC12.Coefficient.Holder
public import LionsC12.Forcing.Cancellation

/-!
# Joint continuity of the blocks and of the coefficient

The blocks of `β`, `v`, `∂ₓv`, `∂ₓ²v`, `∂ₜv` and `R` are finite sums of continuous functions, and
at every time `t ≠ 5/16` at most one block is active (`exists_index_of_Ico`, the `*_eq_block'`
lemmas).  A sum of blocks whose supremum on the `j`-th block tends to zero is continuous
(`continuous_of_blocks`); this gives the joint continuity of `β` and of `𝔞` on `ℝ × ℝ`
(`continuous_β`, `continuous_a`).  The bounds `|R| ≲ ε ℓ_j` and `|L_β v| ≲ ε j ℓ_j` on the `j`-th
block (`abs_Rblock_le_ℓ`, `abs_Lβvblock_le`) are those of the proof of Proposition 5.1; the
uniform convergence of the series of `f` is in `LionsC12.Interval.Forcing`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open Real

variable (D : Cutoffs)

/-! ## Continuity of the individual blocks (jointly in `(t, x)`) -/

theorem continuous_βblock (j : ℕ) : Continuous (fun q : ℝ × ℝ => βblock D j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  simp only [βblock, βmode, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  fun_prop

theorem continuous_βxblock (j : ℕ) : Continuous (fun q : ℝ × ℝ => βxblock D j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  simp only [βxblock, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  fun_prop

theorem continuous_vblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => vblock D ε j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  simp only [vblock, y, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  have hp : Continuous (p (K j m)) := continuous_p _
  fun_prop

theorem continuous_vxblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => vxblock D ε j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  simp only [vxblock, y, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  have hp : Continuous (p' (K j m)) := continuous_p' _
  fun_prop

theorem continuous_vxxblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => vxxblock D ε j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  simp only [vxxblock, y, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  have hp : Continuous (p'' (K j m)) := continuous_p'' _
  fun_prop

theorem continuous_vtblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => vtblock D ε j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  have hη' : Continuous (ηj' D j) := continuous_ηj' D j
  simp only [vtblock, y', θ]
  refine continuous_finsetSum _ fun m _ => ?_
  have hp : Continuous (p (K j m)) := continuous_p _
  fun_prop

theorem continuous_Rblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => Rblock D ε j q.1 q.2) := by
  have hη : Continuous (ηj D j) := continuous_ηj D j
  have hη' : Continuous (ηj' D j) := continuous_ηj' D j
  simp only [Rblock, E, r, y, θ]
  refine continuous_finsetSum _ fun m _ => ?_
  have hp : Continuous (p (K j m)) := continuous_p _
  have hc : Continuous (c (K j m)) := continuous_c _
  fun_prop

/-! ## Reduction of the `finsum`s using only the cutoffs -/

theorem β_eq_block' {j : ℕ} {t : ℝ} (h : ∀ i, i ≠ j → ηj D i t = 0) (x : ℝ) :
    β D t x = βblock D j t x :=
  finsum_eq_single (fun i => βblock D i t x) j fun _i hi => βblock_eq_zero_of_ηj D (h _ hi) x

theorem βx_eq_block' {j : ℕ} {t : ℝ} (h : ∀ i, i ≠ j → ηj D i t = 0) (x : ℝ) :
    βx D t x = βxblock D j t x :=
  finsum_eq_single (fun i => βxblock D i t x) j fun _i hi => βxblock_eq_zero_of_ηj D (h _ hi) x

theorem v_eq_block' (ε : ℝ) {j : ℕ} {t : ℝ} (h : ∀ i, i ≠ j → ηj D i t = 0) (x : ℝ) :
    v D ε t x = vblock D ε j t x :=
  finsum_eq_single (fun i => vblock D ε i t x) j fun _i hi => vblock_eq_zero_of_ηj D ε (h _ hi) x

theorem vx_eq_block' (ε : ℝ) {j : ℕ} {t : ℝ} (h : ∀ i, i ≠ j → ηj D i t = 0) (x : ℝ) :
    vx D ε t x = vxblock D ε j t x :=
  finsum_eq_single (fun i => vxblock D ε i t x) j fun _i hi => vxblock_eq_zero_of_ηj D ε (h _ hi) x

theorem vxx_eq_block' (ε : ℝ) {j : ℕ} {t : ℝ} (h : ∀ i, i ≠ j → ηj D i t = 0) (x : ℝ) :
    vxx D ε t x = vxxblock D ε j t x :=
  finsum_eq_single (fun i => vxxblock D ε i t x) j fun _i hi =>
    vxxblock_eq_zero_of_ηj D ε (h _ hi) x

theorem vt_eq_block' (ε : ℝ) {j : ℕ} {t : ℝ}
    (h : ∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0) (x : ℝ) :
    vt D ε t x = vtblock D ε j t x :=
  finsum_eq_single (fun i => vtblock D ε i t x) j fun _i hi =>
    vtblock_eq_zero_of_ηj D ε (h _ hi).1 (h _ hi).2 x

theorem R_eq_block' (ε : ℝ) {j : ℕ} {t : ℝ}
    (h : ∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0) (x : ℝ) :
    R D ε t x = Rblock D ε j t x :=
  finsum_eq_single (fun i => Rblock D ε i t x) j fun _i hi =>
    Rblock_eq_zero_of_ηj D ε (h _ hi).1 (h _ hi).2 x

/-! ## A single active block near every time `≠ 5/16` -/

theorem eventually_ηj_zero_outside {t₀ : ℝ} (ht : t₀ ∉ Set.Icc (1 / 4 : ℝ) (5 / 16)) :
    ∀ᶠ t in nhds t₀, ∀ i, ηj D i t = 0 ∧ ηj' D i t = 0 := by
  refine Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) ?_
  intro t htm i
  have h : t ∉ Set.Ico (1 / 4 : ℝ) (5 / 16) := fun hc => htm (Set.Ico_subset_Icc_self hc)
  exact ⟨ηj_eq_zero_of_notMem D (notMem_I_of_notMem_Ico h i),
    ηj'_eq_zero_of_notMem D (notMem_I_of_notMem_Ico h i)⟩

private lemma exists_nat_between {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 16) :
    ∃ j : ℕ, 1 ≤ j ∧ d ≤ 1 / (16 * (j : ℝ)) ∧ 1 / (16 * ((j : ℝ) + 1)) < d := by
  have h16d : (0 : ℝ) < 16 * d := by linarith
  have hX1 : (1 : ℝ) ≤ 1 / (16 * d) := by rw [le_div_iff₀ h16d]; linarith
  have hX0 : (0 : ℝ) ≤ 1 / (16 * d) := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(1 : ℝ) / (16 * d)⌋₊ := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by rw [hj]; exact Nat.le_floor (by exact_mod_cast hX1)
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjX : (j : ℝ) ≤ 1 / (16 * d) := by rw [hj]; exact Nat.floor_le hX0
  have hXj : (1 : ℝ) / (16 * d) < (j : ℝ) + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have hh1 : (j : ℝ) * (16 * d) ≤ 1 := (le_div_iff₀ h16d).mp hjX
  have hh2 : (1 : ℝ) < ((j : ℝ) + 1) * (16 * d) := (div_lt_iff₀ h16d).mp hXj
  refine ⟨j, hj1, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith : (0 : ℝ) < 16 * (j : ℝ))]
    nlinarith
  · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 16 * ((j : ℝ) + 1))]
    nlinarith

theorem exists_index_of_Ico {t : ℝ} (h1 : (1 : ℝ) / 4 ≤ t) (h2 : t < 5 / 16) :
    ∃ j, 1 ≤ j ∧ τ j ≤ t ∧ t < τ (j + 1) := by
  obtain ⟨j, hj1, hA, hB⟩ := exists_nat_between (d := 5 / 16 - t) (by linarith) (by linarith)
  refine ⟨j, hj1, ?_, ?_⟩
  · show (5 : ℝ) / 16 - 1 / (16 * (j : ℝ)) ≤ t
    linarith
  · have hτ : τ (j + 1) = 5 / 16 - 1 / (16 * ((j : ℝ) + 1)) := by
      unfold τ
      push_cast
      ring
    rw [hτ]
    linarith

theorem exists_eventually_single_block (t₀ : ℝ) (ht₀ : t₀ ≠ 5 / 16) :
    ∃ j : ℕ, ∀ᶠ t in nhds t₀, ∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0 := by
  by_cases hIcc : t₀ ∈ Set.Icc (1 / 4 : ℝ) (5 / 16)
  · obtain ⟨ha, hb⟩ := hIcc
    have hb' : t₀ < 5 / 16 := lt_of_le_of_ne hb ht₀
    obtain ⟨j, hj1, hτle, hlt⟩ := exists_index_of_Ico ha hb'
    rcases eq_or_lt_of_le hτle with heq | hlt2
    · refine ⟨0, ?_⟩
      have hev := eventually_ηj_zero_at_τ D hj1
      rw [heq] at hev
      exact hev.mono fun t ht i _ => ht i
    · refine ⟨j, ?_⟩
      have hmem : t₀ ∈ I j := ⟨hlt2, hlt⟩
      refine Filter.eventually_of_mem ((isOpen_I j).mem_nhds hmem) ?_
      intro t htm i hi
      exact ⟨ηj_eq_zero_of_notMem D (notMem_I_of_mem_I htm hi),
        ηj'_eq_zero_of_notMem D (notMem_I_of_mem_I htm hi)⟩
  · exact ⟨0, (eventually_ηj_zero_outside D hIcc).mono fun t ht i _ => ht i⟩

/-! ## The general continuity criterion -/

/-- A function of `(t, x)` which locally (away from `t = 5/16`) agrees with one of the
continuous blocks is continuous at every point `(t₀, x₀)` with `t₀ ≠ 5/16`. -/
theorem continuousAt_of_blocks {g : ℝ → ℝ → ℝ} {gb : ℕ → ℝ → ℝ → ℝ}
    (hc : ∀ j, Continuous fun q : ℝ × ℝ => gb j q.1 q.2)
    (heq : ∀ (j : ℕ) (t : ℝ), (∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0) →
      ∀ x, g t x = gb j t x)
    {t₀ : ℝ} (ht₀ : t₀ ≠ 5 / 16) (x₀ : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => g q.1 q.2) (t₀, x₀) := by
  obtain ⟨j, hj⟩ := exists_eventually_single_block D t₀ ht₀
  have hmem : ∀ᶠ q : ℝ × ℝ in nhds (t₀, x₀),
      ∀ i, i ≠ j → ηj D i q.1 = 0 ∧ ηj' D i q.1 = 0 :=
    (continuous_fst.continuousAt (x := (t₀, x₀))).eventually hj
  have hEq : (fun q : ℝ × ℝ => gb j q.1 q.2) =ᶠ[nhds (t₀, x₀)] fun q : ℝ × ℝ => g q.1 q.2 :=
    hmem.mono fun q hq => (heq j q.1 hq q.2).symm
  exact ((hc j).continuousAt).congr hEq

/-- A function of `(t, x)` which locally (away from `t = 5/16`) agrees with one of the
continuous blocks and which is dominated by a continuous function of `t` vanishing at `5/16`
is continuous. -/
theorem continuous_of_blocks {g : ℝ → ℝ → ℝ} {gb : ℕ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ j, Continuous fun q : ℝ × ℝ => gb j q.1 q.2)
    (heq : ∀ (j : ℕ) (t : ℝ), (∀ i, i ≠ j → ηj D i t = 0 ∧ ηj' D i t = 0) →
      ∀ x, g t x = gb j t x)
    (hhc : Continuous h) (hh0 : h (5 / 16) = 0) (hb : ∀ t x, |g t x| ≤ h t) :
    Continuous fun q : ℝ × ℝ => g q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  by_cases ht₀ : t₀ = 5 / 16
  · subst ht₀
    have hg0 : g (5 / 16) x₀ = 0 := by
      have h1 := hb (5 / 16) x₀
      rw [hh0] at h1
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have hdom : Filter.Tendsto (fun q : ℝ × ℝ => h q.1) (nhds ((5 : ℝ) / 16, x₀)) (nhds 0) := by
      rw [← hh0]
      exact (hhc.comp continuous_fst).tendsto _
    have hT : Filter.Tendsto (fun q : ℝ × ℝ => g q.1 q.2) (nhds ((5 : ℝ) / 16, x₀)) (nhds 0) := by
      refine squeeze_zero_norm (fun q => ?_) hdom
      rw [Real.norm_eq_abs]
      exact hb q.1 q.2
    simpa [ContinuousAt, hg0] using hT
  · exact continuousAt_of_blocks D hc heq ht₀ x₀

/-! ## Decaying block bounds -/

theorem abs_Rblock_le_ℓ {ε : ℝ} (hε0 : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) (t x : ℝ) :
    |Rblock D ε j t x| ≤ ε * (D.Cη + 1) * ℓ j := by
  have hℓ0 : 0 < ℓ j := ℓ_pos hj
  have hℓ : ℓ j ≤ 1 / 32 := ℓ_le hj
  have hA : (0 : ℝ) ≤ ε * D.Cη * (ℓ j)⁻¹ + 4 * ε := by
    have h1 : (0 : ℝ) ≤ ε * D.Cη * (ℓ j)⁻¹ :=
      mul_nonneg (mul_nonneg hε0 D.Cη_nonneg) (inv_nonneg.mpr hℓ0.le)
    linarith
  have hkey : (ε * D.Cη * (ℓ j)⁻¹ + 4 * ε) * (ℓ j ^ 2 / 255) + 2 * ε * (ℓ j / 15)
      = ε * D.Cη * ℓ j / 255 + 4 * ε * ℓ j ^ 2 / 255 + 2 * ε * ℓ j / 15 := by
    field_simp
  have hCη : (0 : ℝ) ≤ ε * D.Cη * ℓ j :=
    mul_nonneg (mul_nonneg hε0 D.Cη_nonneg) hℓ0.le
  have hεℓ : (0 : ℝ) ≤ ε * ℓ j := mul_nonneg hε0 hℓ0.le
  calc |Rblock D ε j t x| ≤ ∑ m ∈ Finset.Icc 1 (M j), |E D ε j m t x| := by
        simp only [Rblock]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 (M j), (ε * D.Cη * (ℓ j)⁻¹ * ((K j m : ℝ))⁻¹ ^ 2
          + 4 * ε * ((K j m : ℝ))⁻¹ ^ 2 + 2 * ε * ((K j m : ℝ))⁻¹) :=
        Finset.sum_le_sum fun m _ => abs_E_le D hε0 hj m t x
    _ = (ε * D.Cη * (ℓ j)⁻¹ + 4 * ε) * (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹ ^ 2)
          + 2 * ε * S j := by
        simp only [S]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (ε * D.Cη * (ℓ j)⁻¹ + 4 * ε) * (ℓ j ^ 2 / 255) + 2 * ε * (ℓ j / 15) := by
        have hs1 : (∑ m ∈ Finset.Icc 1 (M j), ((K j m : ℝ))⁻¹ ^ 2) ≤ ℓ j ^ 2 / 255 :=
          sum_K_inv_sq_le hj
        have hs2 : S j ≤ ℓ j / 15 := S_le hj
        have hε2 : (0 : ℝ) ≤ 2 * ε := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hs1 hA) (mul_le_mul_of_nonneg_left hs2 hε2)
    _ = ε * D.Cη * ℓ j / 255 + 4 * ε * ℓ j ^ 2 / 255 + 2 * ε * ℓ j / 15 := hkey
    _ ≤ ε * (D.Cη + 1) * ℓ j := by nlinarith [hCη, hεℓ, hℓ, hℓ0]

/-- The block `L_{β_j}v_j = -∂ₓ(β_j ∂ₓv_j)`. -/
def Lβvblock (ε : ℝ) (j : ℕ) (t x : ℝ) : ℝ :=
  -(βxblock D j t x * vxblock D ε j t x) - βblock D j t x * vxxblock D ε j t x

theorem continuous_Lβvblock (ε : ℝ) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => Lβvblock D ε j q.1 q.2) :=
  ((continuous_βxblock D j).mul (continuous_vxblock D ε j)).neg.sub
    ((continuous_βblock D j).mul (continuous_vxxblock D ε j))

/-- `|L_{β_j}v_j| ≤ |∂ₓβ_j||∂ₓv_j| + |β_j||∂ₓ²v_j| ≤ 4ε M_j S_j ≤ ε/(60(j+1))`. -/
theorem abs_Lβvblock_le {ε : ℝ} (hε0 : 0 ≤ ε) (j : ℕ) (t x : ℝ) :
    |Lβvblock D ε j t x| ≤ ε / (60 * ((j : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Lβvblock, βxblock, vxblock, βblock, vxxblock, M]
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, neg_zero,
      sub_zero, abs_zero]
    positivity
  have h1 : |βxblock D j t x * vxblock D ε j t x| ≤ (M j : ℝ) * (2 * ε * S j) :=
    abs_mul_le_mul (abs_βxblock_le D j t x) (abs_vxblock_le D hε0 hj t x)
  have h2 : |βblock D j t x * vxxblock D ε j t x| ≤ S j * (2 * ε * (M j : ℝ)) :=
    abs_mul_le_mul (abs_βblock_le D hj t x) (abs_vxxblock_le D hε0 hj t x)
  have h3 : Lβvblock D ε j t x
      = -(βxblock D j t x * vxblock D ε j t x + βblock D j t x * vxxblock D ε j t x) := by
    rw [Lβvblock]; ring
  have h5 : 4 * ε * ((M j : ℝ) * S j) ≤ 4 * ε * (1 / (240 * ((j : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left (M_mul_S_le hj) (by linarith)
  have h6 : 4 * ε * (1 / (240 * ((j : ℝ) + 1))) = ε / (60 * ((j : ℝ) + 1)) := by
    field_simp
    ring
  rw [h3, abs_neg]
  refine (abs_add_le _ _).trans ?_
  have h8 : (M j : ℝ) * (2 * ε * S j) + S j * (2 * ε * (M j : ℝ))
      = 4 * ε * ((M j : ℝ) * S j) := by ring
  linarith

/-! ## Distance to the accumulation point -/

theorem inv_le_dist_of_mem_I {j : ℕ} {t : ℝ} (ht : t ∈ I j) :
    1 / (16 * ((j : ℝ) + 1)) ≤ 5 / 16 - t := by
  have h2 : t < τ (j + 1) := ht.2
  have hτ : τ (j + 1) = 5 / 16 - 1 / (16 * ((j : ℝ) + 1)) := by
    unfold τ
    push_cast
    ring
  rw [hτ] at h2
  linarith

theorem ℓ_le_dist_of_mem_I {j : ℕ} {t : ℝ} (ht : t ∈ I j) : ℓ j ≤ 5 / 16 - t := by
  have hj1 : 1 ≤ j := one_le_of_mem_I ht
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have h := inv_le_dist_of_mem_I ht
  have hℓ : ℓ j ≤ 1 / (16 * ((j : ℝ) + 1)) := by
    show (1 : ℝ) / (16 * (j : ℝ) * ((j : ℝ) + 1)) ≤ 1 / (16 * ((j : ℝ) + 1))
    refine one_div_le_one_div_of_le ?_ ?_
    · nlinarith
    · nlinarith
  linarith

/-! ## Decay of `β` towards `t = 5/16` -/

theorem abs_β_le_dist (t x : ℝ) : |β D t x| ≤ |t - 5 / 16| / 15 := by
  by_cases hex : ∃ j, t ∈ I j
  · obtain ⟨j, htj⟩ := hex
    have hj1 : 1 ≤ j := one_le_of_mem_I htj
    have hℓ0 : 0 < ℓ j := ℓ_pos hj1
    have h1 : |βblock D j t x| ≤ S j := abs_βblock_le D hj1 t x
    have h2 : S j ≤ ℓ j / 15 := S_le hj1
    have h3 : ℓ j ≤ 5 / 16 - t := ℓ_le_dist_of_mem_I htj
    have h4 : |t - 5 / 16| = 5 / 16 - t := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [β_eq_block D htj, h4]
    linarith
  · rw [not_exists] at hex
    rw [β_eq_zero D hex, abs_zero]
    positivity

/-! ## The continuity statements -/

theorem continuous_β : Continuous (fun q : ℝ × ℝ => β D q.1 q.2) := by
  refine continuous_of_blocks (D := D) (gb := fun j t x => βblock D j t x)
    (h := fun t => |t - 5 / 16| / 15) (fun j => continuous_βblock D j) ?_ ?_ ?_ ?_
  · intro j t hj x
    exact β_eq_block' D (fun i hi => (hj i hi).1) x
  · fun_prop
  · norm_num
  · intro t x
    exact abs_β_le_dist D t x

theorem continuous_a (ε : ℝ) : Continuous (fun q : ℝ × ℝ => a D ε q.1 q.2) := by
  have hβ := continuous_β D
  show Continuous fun q : ℝ × ℝ => 1 + ε * β D q.1 q.2
  fun_prop

end LionsC12

end
