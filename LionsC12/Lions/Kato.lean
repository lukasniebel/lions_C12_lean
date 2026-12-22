module

public import LionsC12.Lions.Complex
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The realisation in `H` and its square root: Kato's property for symmetric forms

Let `j : V ↪ H` be a complex Gelfand triple and `𝒜 : V → V'` the operator of a bounded, symmetric
and coercive form.  Its realisation in `H` is the unbounded operator

`D(A_H) = {v ∈ V : 𝒜v ∈ H}`, `A_H v = 𝒜v`.

* `realisation j 𝒜` — `A_H`, as a partially defined operator (`LinearPMap`) on `H`;
* `isSelfAdjoint_realisation`, `realisation_nonneg` — `A_H` is positive and self-adjoint;
* `IsPosSqrt S A` — `S` is the positive self-adjoint square root of `A`;
* `exists_isPosSqrt_realisation` — **Kato's square-root property**: `A_H` has a positive
  self-adjoint square root `S` with `D(S) = V`, and `‖S v‖² = 𝔞[v,v]` for every `v ∈ V`.

The square root is obtained from the spectral theorem for the bounded positive operator
`A_H⁻¹` (`CFC.sqrt`): `S` is the inverse of `(A_H⁻¹)^{1/2}`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The realisation in `H` -/

/-- The graph `{(v, h) : v ∈ V, 𝒜v = h ∈ H}` of the realisation in `H`. -/
def realisationGraph (j : V →L[ℂ] H) (A : V →L[ℂ] V →L⋆[ℂ] ℂ) : Submodule ℂ (H × H) where
  carrier := {p | ∃ v, j v = p.1 ∧ A v = ofHL j p.2}
  add_mem' := by
    rintro p q ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
    exact ⟨v + w, by rw [map_add, h1, h3, Prod.fst_add], by
      rw [map_add, h2, h4, Prod.snd_add, map_add]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c p ⟨v, h1, h2⟩
    exact ⟨c • v, by rw [map_smul, h1, Prod.smul_fst], by
      rw [map_smul, h2, Prod.smul_snd, map_smul]⟩

/-- **The realisation `A_H` of `𝒜 : V → V'` in `H`**: `D(A_H) = {v ∈ V : 𝒜v ∈ H}`,
`A_H v = 𝒜v`, as a partially defined operator on `H`. -/
def realisation (j : V →L[ℂ] H) (A : V →L[ℂ] V →L⋆[ℂ] ℂ) : H →ₗ.[ℂ] H :=
  (realisationGraph j A).toLinearPMap

/-- `H → V'` is injective when `V` is dense in `H`. -/
theorem ofHL_injective {j : V →L[ℂ] H} (hd : DenseRange j) : Function.Injective (ofHL j) := by
  rw [injective_iff_map_eq_zero]
  intro h h0
  refine hd.eq_zero_of_inner_right ℂ fun v => ?_
  simpa using congrArg (fun L : V →L⋆[ℂ] ℂ => L v) h0

theorem mem_graph_realisation {j : V →L[ℂ] H} (hj : Function.Injective j) (hd : DenseRange j)
    (A : V →L[ℂ] V →L⋆[ℂ] ℂ) {x y : H} :
    (x, y) ∈ (realisation j A).graph ↔ ∃ v, j v = x ∧ A v = ofHL j y := by
  rw [realisation, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨p, q⟩ ⟨v, h1, h2⟩ h0
    have hv : v = 0 := hj (by rw [map_zero]; exact h1.trans h0)
    apply ofHL_injective hd
    rw [map_zero, ← h2, hv, map_zero]

/-! ### Self-adjointness and square roots of partially defined operators -/

/-- A symmetric, surjective, partially defined operator is self-adjoint. -/
theorem isSelfAdjoint_of_symm_of_surj [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hs : T.IsFormalAdjoint T) (hr : ∀ y, ∃ x : T.domain, T x = y) : IsSelfAdjoint T := by
  have hdense : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨z, hz⟩ := hr x
    have hz0 : (z : H) = 0 := by
      refine ext_inner_right ℂ fun y => ?_
      obtain ⟨w, hw⟩ := hr y
      rw [inner_zero_left, ← hw, ← hs z w, hz, ← inner_conj_symm, hx _ w.2, map_zero]
    rw [← hz, show z = 0 from Subtype.ext hz0, LinearPMap.map_zero]
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.eq_of_le_of_domain_eq (hs.le_adjoint hdense) ?_).symm
  refine le_antisymm (hs.le_adjoint hdense).1 fun x hx => ?_
  obtain ⟨z, hz⟩ := hr ((LinearPMap.adjoint T) ⟨x, hx⟩)
  have hxz : x = z := by
    refine ext_inner_right ℂ fun y => ?_
    obtain ⟨w, hw⟩ := hr y
    have h1 := LinearPMap.adjoint_isFormalAdjoint hdense ⟨x, hx⟩ w
    rw [← hw, ← hs z w, hz, h1]
  rw [hxz]
  exact z.2

/-- `S` is the **positive self-adjoint square root** of the partially defined operator `A`:
`S = S*`, `⟨S x, x⟩ ≥ 0` and `S ∘ S = A` (with the natural domain of the composition). -/
structure IsPosSqrt (S A : H →ₗ.[ℂ] H) [CompleteSpace H] : Prop where
  isSelfAdjoint : IsSelfAdjoint S
  nonneg : ∀ x : S.domain, 0 ≤ (⟪S x, (x : H)⟫_ℂ).re
  sq : ∀ x y : H, (x, y) ∈ A.graph ↔ ∃ z, (x, z) ∈ S.graph ∧ (z, y) ∈ S.graph

/-! ### Symmetric coercive forms -/

/-- `𝒜 : V → V'` is the operator of a symmetric form with `𝔞[v,v] ≥ α ‖v‖²`, `α > 0`. -/
structure IsSymmCoercive (A : V →L[ℂ] V →L⋆[ℂ] ℂ) (α : ℝ) : Prop where
  symm : ∀ v w, A v w = conj (A w v)
  pos : 0 < α
  coercive : ∀ v, α * ‖v‖ ^ 2 ≤ (A v v).re

section Resolvent

variable [CompleteSpace V] {A : V →L[ℂ] V →L⋆[ℂ] ℂ} {α : ℝ}

/-- **Lax–Milgram** for a symmetric coercive form, with right-hand sides in `H`: a bounded
solution operator `L : H → V` with `𝒜 (L h) = h` in `V'`. -/
theorem IsSymmCoercive.exists_solution [CompleteSpace H] (hA : IsSymmCoercive A α)
    (j : V →L[ℂ] H) : ∃ L : H →L[ℂ] V, ∀ h, A (L h) = ofHL j h := by
  set C : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin A.flip
  have hC : ∀ v w, ⟪C v, w⟫_ℂ = A w v := fun v w =>
    InnerProductSpace.continuousLinearMapOfBilin_apply A.flip v w
  have hunit : IsUnit C := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map C (c := ⟨α, hA.pos.le⟩)
      hA.pos fun x => ?_
    rw [hC]
    calc ‖x‖ ^ 2 * α = α * ‖x‖ ^ 2 := mul_comm _ _
      _ ≤ (A x x).re := hA.coercive x
      _ ≤ ‖A x x‖ := Complex.re_le_norm _
  obtain ⟨B, hB⟩ := hunit.exists_right_inv
  refine ⟨B.comp (ContinuousLinearMap.adjoint j), fun h => ?_⟩
  ext w
  have h1 : C (B (ContinuousLinearMap.adjoint j h)) = ContinuousLinearMap.adjoint j h :=
    congrArg (fun T : V →L[ℂ] V => T (ContinuousLinearMap.adjoint j h)) hB
  rw [ContinuousLinearMap.comp_apply, hA.symm, ← hC, inner_conj_symm, h1,
    ContinuousLinearMap.adjoint_inner_right, ofHL_apply]

omit [CompleteSpace V] in
/-- `Re 𝔞[v,v] ≤ ‖𝒜‖ ‖v‖²`. -/
theorem re_self_le_opNorm (A : V →L[ℂ] V →L⋆[ℂ] ℂ) (v : V) : (A v v).re ≤ ‖A‖ * ‖v‖ ^ 2 :=
  calc (A v v).re ≤ ‖A v v‖ := Complex.re_le_norm _
    _ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := by gcongr; exact A.le_opNorm v
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

end Resolvent

/-- If `N : E → F` has dense range and `‖M k‖ ≤ c ‖N k‖`, every `f : F` is the first component of
a point of the closure of `{(N k, M k)}`. -/
theorem exists_mem_closure_range_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (N : E →L[ℂ] F) (M : E →L[ℂ] G) (hN : DenseRange N) {c : ℝ}
    (hM : ∀ k, ‖M k‖ ≤ c * ‖N k‖) (f : F) :
    ∃ g : G, (f, g) ∈ closure (range fun k => (N k, M k)) := by
  obtain ⟨y, hy, hyf⟩ := mem_closure_iff_seq_limit.1 (hN f)
  choose x hx using hy
  have hcau : CauchySeq fun n => M (x n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h0 : Tendsto (fun p : ℕ × ℕ => c * dist (y p.1) (y p.2)) atTop (𝓝 0) := by
      have := (cauchySeq_iff_tendsto_dist_atTop_0.1 hyf.cauchySeq).const_mul c
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h0
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← hx, ← hx, ← map_sub]
    exact hM _
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨g, mem_closure_iff_seq_limit.2 ⟨fun n => (N (x n), M (x n)), fun n => ⟨x n, rfl⟩, ?_⟩⟩
  simp only [hx]
  exact hyf.prodMk_nhds hg

section Kato

variable [CompleteSpace V] [CompleteSpace H] {A : V →L[ℂ] V →L⋆[ℂ] ℂ} {α : ℝ} {j : V →L[ℂ] H}

/-- The bounded operator `R = A_H^{-1/2}` of a symmetric coercive form: it is symmetric, positive
and injective, `R² = A_H⁻¹`, its range is `V`, and `‖h‖² = 𝔞[v,v]` for `v = R h`. -/
theorem IsSymmCoercive.exists_inv_sqrt (hA : IsSymmCoercive A α) (hj : Function.Injective j)
    (hd : DenseRange j) :
    ∃ R : H →L[ℂ] H, (∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ) ∧ (∀ x, 0 ≤ (⟪R x, x⟫_ℂ).re) ∧
      Function.Injective R ∧
      (∀ x y, (∃ v, j v = x ∧ A v = ofHL j y) ↔ x = R (R y)) ∧
      (∀ h, ∃ v, j v = R h ∧ (A v v).re = ‖h‖ ^ 2) ∧
      ∀ v, ∃ h, j v = R h ∧ (A v v).re = ‖h‖ ^ 2 := by
  obtain ⟨L, hL⟩ := hA.exists_solution j
  have hAinj : ∀ v, A v = 0 → v = 0 := fun v hv => by
    have h1 := hA.coercive v
    rw [hv, zero_apply, Complex.zero_re] at h1
    have h2 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hA.pos
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  -- `T = A_H⁻¹`
  set T : H →L[ℂ] H := j.comp L
  have hT : ∀ k l, ⟪T k, l⟫_ℂ = A (L l) (L k) := fun k l => by rw [hL]; rfl
  have hTpos : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have him : ((A (L x) (L x)).re : ℂ) = A (L x) (L x) :=
      Complex.conj_eq_iff_re.1 (hA.symm _ _).symm
    rw [hT]
    exact ⟨him, (mul_nonneg hA.pos.le (sq_nonneg _)).trans (hA.coercive _)⟩
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have h1 : L k = 0 := hj (by rw [map_zero]; exact hk)
    apply ofHL_injective hd
    rw [← hL, h1, map_zero, map_zero]
  -- its square root
  set R : H →L[ℂ] H := CFC.sqrt T
  have hRpos : R.IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive).1 (CFC.sqrt_nonneg T)
  have hRR : ∀ x, R (R x) = T x := fun x =>
    congrArg (fun S : H →L[ℂ] H => S x) (CFC.sqrt_mul_sqrt_self T hTpos)
  have hsymm : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := hRpos.isSymmetric
  have hRinj : Function.Injective R := fun x y h => hTinj (by rw [← hRR, ← hRR, h])
  have hRdense : DenseRange R := by
    rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
      Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro x hx
    apply hRinj
    rw [map_zero]
    refine ext_inner_left ℂ fun y => ?_
    rw [← hsymm, inner_zero_right]
    exact hx _ ⟨y, rfl⟩
  have hLdense : DenseRange L := by
    rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
      Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    -- `M v ∈ V` represents `⟨v, ·⟩_V` through the form
    obtain ⟨M, hM⟩ := hA.exists_solution (ContinuousLinearMap.id ℂ V)
    have h1 : ∀ k, ⟪j (M v), k⟫_ℂ = 0 := fun k => by
      have h2 : ⟪j (M v), k⟫_ℂ = A (L k) (M v) := by rw [hL]; rfl
      have h3 : A (M v) (L k) = ⟪L k, v⟫_ℂ := by rw [hM]; rfl
      have h4 : ⟪L k, v⟫_ℂ = 0 := hv _ ⟨k, rfl⟩
      rw [h2, hA.symm, h3, h4, map_zero]
    have h4 : M v = 0 := hj (by rw [map_zero]; exact inner_self_eq_zero.1 (h1 _))
    have h5 : ofHL (ContinuousLinearMap.id ℂ V) v = 0 := by rw [← hM, h4, map_zero]
    simpa using congrArg (fun ℓ : V →L⋆[ℂ] ℂ => ℓ v) h5
  -- the isometry `R k ↦ L k` between `H` and `(V, 𝔞)`
  have hiso : ∀ k, (A (L k) (L k)).re = ‖R k‖ ^ 2 := fun k => by
    rw [← hT, ← hRR, hsymm, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  have hLR : ∀ k, ‖L k‖ ≤ Real.sqrt α⁻¹ * ‖R k‖ := fun k => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hA.pos.le), ← hiso, inv_mul_eq_div,
      le_div_iff₀ hA.pos, mul_comm]
    exact hA.coercive _
  have hRL : ∀ k, ‖R k‖ ≤ Real.sqrt ‖A‖ * ‖L k‖ := fun k => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (norm_nonneg A), ← hiso]
    exact re_self_le_opNorm A _
  -- closed relations
  have hA2 : Continuous fun v : V => (A v v).re :=
    (reDual.continuous.comp A.continuous).clm_apply continuous_id
  refine ⟨R, hsymm, fun x => hRpos.re_inner_nonneg_left x, hRinj, fun x y => ⟨?_, ?_⟩,
    fun h => ?_, fun v => ?_⟩
  · rintro ⟨v, rfl, hv⟩
    have h1 : v = L y := sub_eq_zero.1 (hAinj _ (by rw [map_sub, hv, hL, sub_self]))
    rw [hRR, h1]
    rfl
  · rintro rfl
    exact ⟨L y, (hRR y).symm, hL y⟩
  · obtain ⟨v, hv⟩ := exists_mem_closure_range_prod R L hRdense hLR h
    have hcl : IsClosed {p : H × V | j p.2 = R p.1 ∧ (A p.2 p.2).re = ‖p.1‖ ^ 2} :=
      (isClosed_eq (j.continuous.comp continuous_snd) (R.continuous.comp continuous_fst)).inter
        (isClosed_eq (hA2.comp continuous_snd) (continuous_fst.norm.pow 2))
    refine ⟨v, closure_minimal ?_ hcl hv⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨(hRR k).symm, hiso k⟩
  · obtain ⟨h, hh⟩ := exists_mem_closure_range_prod L R hLdense hRL v
    have hcl : IsClosed {p : V × H | j p.1 = R p.2 ∧ (A p.1 p.1).re = ‖p.2‖ ^ 2} :=
      (isClosed_eq (j.continuous.comp continuous_fst) (R.continuous.comp continuous_snd)).inter
        (isClosed_eq (hA2.comp continuous_fst) (continuous_snd.norm.pow 2))
    refine ⟨h, closure_minimal ?_ hcl hh⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨(hRR k).symm, hiso k⟩

/-- The inverse of a bounded injective operator, as a partially defined operator. -/
def invPMap (R : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (LinearMap.range ((R : H →ₗ[ℂ] H).prod LinearMap.id)).toLinearPMap

omit [CompleteSpace H] in
theorem mem_graph_invPMap {R : H →L[ℂ] H} (hR : Function.Injective R) {x y : H} :
    (x, y) ∈ (invPMap R).graph ↔ x = R y := by
  rw [invPMap, Submodule.toLinearPMap_graph_eq]
  · constructor
    · rintro ⟨k, hk⟩
      rw [Prod.ext_iff] at hk
      have h1 : R k = x := hk.1
      have h2 : k = y := hk.2
      rw [← h1, h2]
    · rintro rfl
      exact ⟨y, rfl⟩
  · rintro _ ⟨k, rfl⟩ h0
    exact hR (by rw [map_zero]; exact h0)

omit [CompleteSpace H] in
theorem mem_domain_invPMap {R : H →L[ℂ] H} (hR : Function.Injective R) (y : H) :
    ∃ h : R y ∈ (invPMap R).domain, invPMap R ⟨R y, h⟩ = y := by
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).1 ((mem_graph_invPMap hR).2 (rfl : R y = R y))
  have hz : R y ∈ (invPMap R).domain := by
    have h := z.2
    rwa [show (z : H) = R y from hz1] at h
  refine ⟨hz, ?_⟩
  rw [show (⟨R y, hz⟩ : (invPMap R).domain) = z from Subtype.ext hz1.symm]
  exact hz2

omit [CompleteSpace H] in
theorem eq_of_mem_domain_invPMap {R : H →L[ℂ] H} (hR : Function.Injective R)
    (x : (invPMap R).domain) : (x : H) = R (invPMap R x) :=
  (mem_graph_invPMap hR).1 (LinearPMap.mem_graph _ x)

/-- **Kato's square-root property for a symmetric coercive form.**  The realisation `A_H` has a
positive self-adjoint square root `S = A_H^{1/2}` with `D(S) = V` (as a subspace of `H`) and
`‖A_H^{1/2} v‖²_H = 𝔞[v,v]` for all `v ∈ V`. -/
theorem IsSymmCoercive.exists_isPosSqrt_realisation (hA : IsSymmCoercive A α)
    (hj : Function.Injective j) (hd : DenseRange j) :
    ∃ S : H →ₗ.[ℂ] H, IsPosSqrt S (realisation j A) ∧ (S.domain : Set H) = range j ∧
      ∀ (v : V) (hv : j v ∈ S.domain), ‖S ⟨j v, hv⟩‖ ^ 2 = (A v v).re := by
  obtain ⟨R, hsymm, hpos, hinj, hsq, hRV, hVR⟩ := hA.exists_inv_sqrt hj hd
  refine ⟨invPMap R, ⟨isSelfAdjoint_of_symm_of_surj (fun x y => ?_) (fun y => ?_), fun x => ?_,
    fun x y => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [eq_of_mem_domain_invPMap hinj y, eq_of_mem_domain_invPMap hinj x, hsymm]
  · obtain ⟨h, hh⟩ := mem_domain_invPMap hinj y
    exact ⟨_, hh⟩
  · have h1 := hpos (invPMap R x)
    rw [← eq_of_mem_domain_invPMap hinj x, ← inner_conj_symm, Complex.conj_re] at h1
    exact h1
  · rw [mem_graph_realisation hj hd, hsq]
    constructor
    · rintro rfl
      exact ⟨R y, (mem_graph_invPMap hinj).2 rfl, (mem_graph_invPMap hinj).2 rfl⟩
    · rintro ⟨z, h1, h2⟩
      rw [(mem_graph_invPMap hinj).1 h1, (mem_graph_invPMap hinj).1 h2]
  · ext x
    constructor
    · intro hx
      obtain ⟨v, hv, -⟩ := hRV (invPMap R ⟨x, hx⟩)
      exact ⟨v, by rw [hv, ← eq_of_mem_domain_invPMap hinj ⟨x, hx⟩]⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨h, hh, -⟩ := hVR v
      obtain ⟨hm, -⟩ := mem_domain_invPMap hinj h
      rw [hh]
      exact hm
  · obtain ⟨h, hh, he⟩ := hVR v
    have h1 := eq_of_mem_domain_invPMap hinj ⟨j v, hv⟩
    rw [he, hinj (hh.symm.trans h1)]

/-- The realisation `A_H` of a symmetric coercive form is **self-adjoint**. -/
theorem IsSymmCoercive.isSelfAdjoint_realisation (hA : IsSymmCoercive A α)
    (hj : Function.Injective j) (hd : DenseRange j) : IsSelfAdjoint (realisation j A) := by
  obtain ⟨L, hL⟩ := hA.exists_solution j
  refine isSelfAdjoint_of_symm_of_surj (fun x y => ?_) fun y => ?_
  · obtain ⟨v, hv, h1⟩ := (mem_graph_realisation hj hd A).1 (LinearPMap.mem_graph _ x)
    obtain ⟨w, hw, h2⟩ := (mem_graph_realisation hj hd A).1 (LinearPMap.mem_graph _ y)
    have e1 : ⟪j w, realisation j A x⟫_ℂ = A v w := by rw [h1]; rfl
    have e2 : ⟪j v, realisation j A y⟫_ℂ = A w v := by rw [h2]; rfl
    rw [← hv, ← hw, e2, ← inner_conj_symm, e1, hA.symm w v]
  · obtain ⟨z, -, hz⟩ := (LinearPMap.mem_graph_iff _).1
      ((mem_graph_realisation hj hd A).2 ⟨L y, rfl, hL y⟩)
    exact ⟨z, hz⟩

omit [CompleteSpace V] [CompleteSpace H] in
/-- The realisation `A_H` of a symmetric coercive form is **positive**. -/
theorem IsSymmCoercive.realisation_nonneg (hA : IsSymmCoercive A α)
    (hj : Function.Injective j) (hd : DenseRange j) (x : (realisation j A).domain) :
    0 ≤ (⟪realisation j A x, (x : H)⟫_ℂ).re := by
  obtain ⟨v, hv, h1⟩ := (mem_graph_realisation hj hd A).1 (LinearPMap.mem_graph _ x)
  have e1 : ⟪j v, realisation j A x⟫_ℂ = A v v := by rw [h1]; rfl
  rw [← inner_conj_symm, Complex.conj_re, ← hv, e1]
  exact (mul_nonneg hA.pos.le (sq_nonneg _)).trans (hA.coercive v)

end Kato

end LionsC12
