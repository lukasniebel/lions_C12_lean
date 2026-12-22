module

public import LionsC12.Domains.WeakSolution
public import LionsC12.Spaces.L2Op
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Localisation by parabolic rescaling

The localisation step in the proof of Corollary 1.2 of the paper.  Let `W` be a solution on `ℝ^d`
of `∂ₛW - div(𝔅∇W) = G` which is supported in a compact set `K` in space and vanishes for
`s ∉ (1/8,7/8)`, and let `x₀ + rK ⊂ Ω`, `0 < r ≤ 1`.  With `s = r⁻²t` and `z = r⁻¹(x - x₀)` set
`U(t,x) = W(s,z)`, `F(t,x) = r⁻²G(s,z)` on `(0,1) × Ω`.

* `pullL r x₀ Ω : L²(ℝ^d;G) → L²(Ω;G)`, `h ↦ h(r⁻¹(· - x₀))` — the dilation followed by the
  restriction to `Ω`; it multiplies the norm of a function supported in `K` by `r^{d/2}`
  (`norm_pullL_sq`);
* `exists_pullV` — the same map from the elements of `H¹(ℝ^d)` supported in `K` to `H¹₀(Ω)`, with
  the gradient `r⁻¹(∇v)(z)`; membership in `H¹₀(Ω)` uses a cut-off function equal to `1` near `K`;
* `pullL_weak` — the change of variables in the weak formulation;
* `HasWeakDeriv.comp_div` — the change of variables in time, for functions that vanish near the
  end points and are extended by zero;
* `IsWeakSol.localise` — `U` solves `∂ₜU - div(𝔟∇U) = F` on `(0,1) × Ω`, `𝔟(t,x) = 𝔅(s,z)`;
* `not_memLp_pull` — `∫₀¹ ‖∂ₜU‖² = r^{d-2} ∫₀¹ ‖∂ₛW‖²`, so that `∂ₛW ∉ L²` implies `∂ₜU ∉ L²`.
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {d : ℕ}

/-! ### The change of variables -/

/-- `z = r⁻¹(x - x₀)`. -/
def dilz (r : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := r⁻¹ • (x - x₀)

theorem continuous_dilz (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Continuous (dilz r x₀) := by
  unfold dilz; fun_prop

theorem contDiff_dilz (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 1 (dilz r x₀) := by
  unfold dilz; fun_prop

theorem dilz_add_smul {r : ℝ} (hr : 0 < r) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    dilz r x₀ (x₀ + r • z) = z := by
  rw [dilz, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

theorem add_smul_dilz {r : ℝ} (hr : 0 < r) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    x₀ + r • dilz r x₀ x = x := by
  rw [dilz, smul_inv_smul₀ hr.ne', add_sub_cancel]

/-- `∫ g(r⁻¹(x - x₀)) dx = r^d ∫ g(z) dz`. -/
theorem integral_comp_dilz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
    (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, g (dilz r x₀ x) = r ^ d • ∫ z, g z := by
  have h := integral_sub_right_eq_self (μ := volume) (fun x => g (r⁻¹ • x)) x₀
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, finrank_euclideanSpace_fin] at h
  exact h

theorem quasiMeasurePreserving_dilz {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (dilz r x₀) :=
  (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')).comp
    (measurePreserving_sub_right volume x₀).quasiMeasurePreserving

theorem integrable_comp_dilz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ}
    (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : Integrable g) : Integrable fun x => g (dilz r x₀ x) :=
  (hg.comp_smul (inv_ne_zero hr.ne')).comp_sub_right x₀

theorem ae_comp_dilz {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) → Prop} (h : ∀ᵐ z ∂(volume.restrict univ), p z) :
    ∀ᵐ x, p (dilz r x₀ x) := by
  rw [Measure.restrict_univ] at h
  exact (quasiMeasurePreserving_dilz hr x₀).ae h

/-! ### Dilation and restriction on `L²` -/

section Pull

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

/-- The function `x ↦ B(z)h(z)`, `z = r⁻¹(x - x₀)`. -/
def pullF (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (B : EuclideanSpace ℝ (Fin d) → F →L[ℂ] G)
    (h : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : G :=
  B (dilz r x₀ x) (h (dilz r x₀ x))

theorem isL2Op_pull {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {B : EuclideanSpace ℝ (Fin d) → F →L[ℂ] G}
    (hB : Continuous B) {M : ℝ} (hM : ∀ z, ‖B z‖ ≤ M) :
    IsL2Op (volume.restrict univ) (volume.restrict Ω) (pullF r x₀ B) (r ^ d * M ^ 2) := by
  have hle : ∀ (h : EuclideanSpace ℝ (Fin d) → F) z, ‖B z (h z)‖ ^ 2 ≤ M ^ 2 * ‖h z‖ ^ 2 := by
    intro h z
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B z).le_of_opNorm_le (hM z) _) 2
  have hint : ∀ {h : EuclideanSpace ℝ (Fin d) → F}, MemLp h 2 →
      Integrable fun z => ‖B z (h z)‖ ^ 2 := by
    intro h hh
    have hm : AEStronglyMeasurable fun z => B z (h z) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hB.aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
    refine (((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh).const_mul
      (M ^ 2)).mono' (hm.norm.pow 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle h z
  refine ⟨fun f g => ?_, fun c f => ?_, fun h => ?_, fun h => ?_, fun {f} h => ?_⟩
  · funext x; exact map_add _ _ _
  · funext x; exact map_smul _ _ _
  · rw [Measure.restrict_univ] at h
    filter_upwards [ae_restrict_of_ae ((quasiMeasurePreserving_dilz hr x₀).ae_eq_comp h)] with x hx
    simp only [Function.comp_apply] at hx
    rw [pullF, hx, pullF]
  · rw [Measure.restrict_univ] at h
    refine MemLp.restrict Ω ?_
    have hm : AEStronglyMeasurable (pullF r x₀ B _) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hB.comp (continuous_dilz r x₀)).aestronglyMeasurable.prodMk
          (h.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_dilz hr x₀)))
    exact (memLp_two_iff_integrable_sq_norm hm).2 (integrable_comp_dilz hr x₀ (hint h))
  · rw [Measure.restrict_univ] at h ⊢
    calc ∫ x in Ω, ‖pullF r x₀ B f x‖ ^ 2
        ≤ ∫ x, ‖pullF r x₀ B f x‖ ^ 2 :=
          setIntegral_le_integral (integrable_comp_dilz hr x₀ (hint h))
            (Eventually.of_forall fun x => sq_nonneg _)
      _ = r ^ d * ∫ z, ‖B z (f z)‖ ^ 2 :=
          integral_comp_dilz hr x₀ fun z => ‖B z (f z)‖ ^ 2
      _ ≤ r ^ d * ∫ z, M ^ 2 * ‖f z‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (integral_mono (hint h) ?_ (hle f)) (pow_pos hr d).le
          exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).const_mul _
      _ = _ := by rw [integral_const_mul, mul_assoc]

theorem isL2Op_pullId {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsL2Op (volume.restrict univ) (volume.restrict Ω)
      (pullF r x₀ fun _ => ContinuousLinearMap.id ℂ G) (r ^ d * 1 ^ 2) :=
  isL2Op_pull hr x₀ Ω continuous_const fun _ => ContinuousLinearMap.norm_id_le

/-- Dilation followed by restriction, `h ↦ h(r⁻¹(· - x₀))`, from `L²(ℝ^d;G)` to `L²(Ω;G)`. -/
def pullL {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Lp G 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp G 2 (volume.restrict Ω) :=
  (isL2Op_pullId hr x₀ Ω).toCLM

theorem coe_pullL_of_ae {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {h : Lp G 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d))))}
    {g : EuclideanSpace ℝ (Fin d) → G} (e : h =ᵐ[volume.restrict univ] g) :
    ⇑(pullL hr x₀ Ω h) =ᵐ[volume.restrict Ω] fun x => g (dilz r x₀ x) :=
  (isL2Op_pullId hr x₀ Ω).coe_toCLM_of_ae e

/-- `‖h(r⁻¹(· - x₀))‖²_{L²(Ω)} = r^d ‖h‖²` for `h` supported in `K`, if `x₀ + rK ⊆ Ω`. -/
theorem norm_pullL_sq {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ z ∈ K, x₀ + r • z ∈ Ω)
    {h : Lp G 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : ∀ᵐ z ∂(volume.restrict univ), z ∉ K → h z = 0) :
    ‖pullL hr x₀ Ω h‖ ^ 2 = r ^ d * ‖h‖ ^ 2 := by
  have hn : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (k : Lp G 2 (volume.restrict S)),
      ‖k‖ ^ 2 = ∫ x in S, ‖k x‖ ^ 2 := fun k => by
    conv_lhs => rw [← Lp.toLp_coeFn k (Lp.memLp k)]
    exact norm_toLp_sq (Lp.memLp k)
  have h0 : ∀ᵐ x, x ∉ Ω → ‖h (dilz r x₀ x)‖ ^ 2 = 0 := by
    filter_upwards [ae_comp_dilz hr x₀ hs] with x hx hxΩ
    rw [hx fun hz => hxΩ (add_smul_dilz hr x₀ x ▸ hK _ hz), norm_zero, zero_pow two_ne_zero]
  rw [hn, hn, setIntegral_univ, ← smul_eq_mul, ← integral_comp_dilz hr x₀ fun z => ‖h z‖ ^ 2,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero h0]
  refine integral_congr_ae ?_
  filter_upwards [coe_pullL_of_ae hr x₀ Ω (ae_eq_refl h)] with x hx
  rw [hx]

end Pull

/-! ### Dilation and restriction on `H¹` -/

/-- `∇(ψ(r⁻¹(x - x₀))) = r⁻¹(∇ψ)(r⁻¹(x - x₀))`. -/
theorem grad_comp_dilz {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Differentiable ℝ ψ) (r : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    grad (fun x => ψ (dilz r x₀ x)) x = (r : ℂ)⁻¹ • grad ψ (dilz r x₀ x) := by
  have h1 : HasFDerivAt (dilz r x₀) (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹
  have h2 : HasFDerivAt (fun x => ψ (dilz r x₀ x)) _ x :=
    (hψ (dilz r x₀ x)).hasFDerivAt.comp x h1
  ext i
  rw [grad, h2.fderiv]
  simp [grad]

/-- `∇(ηφ) = φ∇η + η∇φ`. -/
theorem grad_mul {η φ : EuclideanSpace ℝ (Fin d) → ℂ} (hη : Differentiable ℝ η)
    (hφ : Differentiable ℝ φ) (z : EuclideanSpace ℝ (Fin d)) :
    grad (fun z => η z * φ z) z = φ z • grad η z + η z • grad φ z := by
  ext i
  have h := (hη z).hasFDerivAt.mul (hφ z).hasFDerivAt
  change fderiv ℝ (η * φ) z _ = _
  rw [h.fderiv]
  simp [grad, add_comm]

/-- A cut-off function: for `K` compact and `V ⊇ K` open there is `η ∈ C_c^∞(V)` which equals `1`
in a neighbourhood of `K`. -/
theorem exists_cutoffΩ {K V : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) : ∃ η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ V ∧ ∀ z ∈ K, η z = 1 ∧ fderiv ℝ η z = 0 := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨f, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (n := ⊤) hK.isClosed hKL
  have hsub : tsupport f ⊆ L := closure_minimal
    (fun z hz => by_contra fun h => hz (h2 z h)) hL.isClosed
  refine ⟨f, f.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hLV, fun z hz => ?_⟩
  have hev : f =ᶠ[𝓝 z] fun _ => 1 := h1.filter_mono (nhds_le_nhdsSet hz)
  exact ⟨hev.self_of_nhds, by rw [hev.fderiv_eq, fderiv_const_apply]⟩

section Cutoff

variable {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : IsTestFunΩ univ η)

include hη in
theorem exists_bound_cutoff (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    ∃ M : ℝ, ∀ z, ‖η z • ContinuousLinearMap.id ℂ F‖ ≤ M :=
  (hη.continuous.smul continuous_const).bounded_above_of_compact_support
    hη.hasCompactSupport.smul_right

include hη in
theorem continuous_span_grad :
    Continuous fun z => ContinuousLinearMap.toSpanSingleton ℂ (grad η z) :=
  (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin d))).continuous.comp hη.continuous_grad

include hη in
theorem exists_bound_span_grad :
    ∃ M : ℝ, ∀ z, ‖ContinuousLinearMap.toSpanSingleton ℂ (grad η z)‖ ≤ M :=
  (continuous_span_grad hη).bounded_above_of_compact_support
    (hη.hasCompactSupport_grad.comp_left (g := ContinuousLinearMap.toSpanSingleton ℂ) (by simp))

/-- `h ↦ (ηh)(r⁻¹(· - x₀))`. -/
def cutL (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Lp F 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp F 2 (volume.restrict Ω) :=
  (isL2Op_pull hr x₀ Ω (hη.continuous.smul continuous_const)
    (exists_bound_cutoff hη F).choose_spec).toCLM

/-- `h ↦ (h∇η)(r⁻¹(· - x₀))`. -/
def crossL : L2Ω d univ →L[ℂ] L2Ωvec d Ω :=
  (isL2Op_pull hr x₀ Ω (continuous_span_grad hη) (exists_bound_span_grad hη).choose_spec).toCLM

theorem coe_cutL_of_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {h : Lp F 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d))))}
    {g : EuclideanSpace ℝ (Fin d) → F} (e : h =ᵐ[volume.restrict univ] g) :
    ⇑(cutL hr x₀ Ω hη F h) =ᵐ[volume.restrict Ω]
      fun x => η (dilz r x₀ x) • g (dilz r x₀ x) :=
  (isL2Op_pull hr x₀ Ω (hη.continuous.smul continuous_const)
    (exists_bound_cutoff hη F).choose_spec).coe_toCLM_of_ae e

theorem coe_crossL_of_ae {h : L2Ω d univ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (e : h =ᵐ[volume.restrict univ] g) :
    ⇑(crossL hr x₀ Ω hη h) =ᵐ[volume.restrict Ω]
      fun x => g (dilz r x₀ x) • grad η (dilz r x₀ x) :=
  (isL2Op_pull hr x₀ Ω (continuous_span_grad hη)
    (exists_bound_span_grad hη).choose_spec).coe_toCLM_of_ae e

/-- For a test function `φ` on `ℝ^d` and `supp η ⊂ r⁻¹(Ω - x₀)`, `(ηφ)(r⁻¹(· - x₀))` is a test
function on `Ω`, with the gradient `r⁻¹(φ∇η + η∇φ)(r⁻¹(· - x₀))`. -/
theorem graphMap_cut_mem (hs : ∀ z ∈ tsupport η, x₀ + r • z ∈ Ω)
    (p : WithLp 2 (L2Ω d univ × L2Ωvec d univ)) (hp : p ∈ testGraphΩ d univ) :
    graphMap (cutL hr x₀ Ω hη ℂ) ((r : ℂ)⁻¹ • crossL hr x₀ Ω hη)
      ((r : ℂ)⁻¹ • cutL hr x₀ Ω hη (EuclideanSpace ℂ (Fin d))) p ∈ testGraphΩ d Ω := by
  obtain ⟨φ, g1, g2, g3, e1, e2⟩ := hp
  have hψ1 : ContDiff ℝ 1 fun z => η z * φ z := hη.contDiff.mul g1
  have hsub : tsupport (fun x => η (dilz r x₀ x) * φ (dilz r x₀ x))
      ⊆ dilz r x₀ ⁻¹' tsupport η := by
    refine closure_minimal (fun x hx => ?_)
      ((isClosed_tsupport η).preimage (continuous_dilz r x₀))
    refine subset_tsupport η fun h0 => hx ?_
    simp only [h0, zero_mul]
  refine ⟨fun x => η (dilz r x₀ x) * φ (dilz r x₀ x), ?_, ?_, fun x hx => ?_,
    coe_cutL_of_ae hr x₀ Ω hη e1, ?_⟩
  · exact hψ1.comp (g := fun z => η z * φ z) (contDiff_dilz r x₀)
  · refine HasCompactSupport.of_support_subset_isCompact
      (hη.hasCompactSupport.isCompact.image (f := fun z => x₀ + r • z) (by fun_prop))
      fun x hx => ?_
    exact ⟨dilz r x₀ x, hsub (subset_tsupport _ hx), add_smul_dilz hr x₀ x⟩
  · have := hs _ (hsub hx)
    rwa [add_smul_dilz hr] at this
  · rw [graphMap_apply]
    set A : L2Ωvec d Ω := crossL hr x₀ Ω hη (WithLp.ofLp p).1
    set B : L2Ωvec d Ω := cutL hr x₀ Ω hη (EuclideanSpace ℂ (Fin d)) (WithLp.ofLp p).2
    change ⇑((r : ℂ)⁻¹ • A + (r : ℂ)⁻¹ • B) =ᵐ[volume.restrict Ω] _
    filter_upwards [Lp.coeFn_add ((r : ℂ)⁻¹ • A) ((r : ℂ)⁻¹ • B), Lp.coeFn_smul (r : ℂ)⁻¹ A,
      Lp.coeFn_smul (r : ℂ)⁻¹ B, coe_crossL_of_ae hr x₀ Ω hη e1, coe_cutL_of_ae hr x₀ Ω hη e2]
      with x x1 x2 x3 x4 x5
    rw [x1, Pi.add_apply, x2, x3, Pi.smul_apply, Pi.smul_apply, x4, x5,
      grad_comp_dilz (ψ := fun z => η z * φ z) (hψ1.differentiable one_ne_zero),
      grad_mul hη.differentiable (g1.differentiable one_ne_zero), smul_add]

/-- `v ↦ (ηv)(r⁻¹(· - x₀))`, from `H¹(ℝ^d)` to `H¹₀(Ω)`. -/
def cutV (hs : ∀ z ∈ tsupport η, x₀ + r • z ∈ Ω) : H10Ω d univ →L[ℂ] H10Ω d Ω :=
  closureMap (testGraphΩ d univ) (testGraphΩ d Ω)
    (graphMap (cutL hr x₀ Ω hη ℂ) ((r : ℂ)⁻¹ • crossL hr x₀ Ω hη)
      ((r : ℂ)⁻¹ • cutL hr x₀ Ω hη (EuclideanSpace ℂ (Fin d)))) (graphMap_cut_mem hr x₀ Ω hη hs)

theorem valΩ_cutV (hs : ∀ z ∈ tsupport η, x₀ + r • z ∈ Ω) (v : H10Ω d univ) :
    valΩ d Ω (cutV hr x₀ Ω hη hs v) = cutL hr x₀ Ω hη ℂ (valΩ d univ v) := rfl

theorem gradΩ_cutV (hs : ∀ z ∈ tsupport η, x₀ + r • z ∈ Ω) (v : H10Ω d univ) :
    gradΩ d Ω (cutV hr x₀ Ω hη hs v) = (r : ℂ)⁻¹ • crossL hr x₀ Ω hη (valΩ d univ v)
      + (r : ℂ)⁻¹ • cutL hr x₀ Ω hη (EuclideanSpace ℂ (Fin d)) (gradΩ d univ v) := rfl

/-- If `η = 1` on `K` and `h` is supported in `K`, then `ηh = h`. -/
theorem cutL_eq_pullL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {K : Set (EuclideanSpace ℝ (Fin d))} (h1 : ∀ z ∈ K, η z = 1)
    {h : Lp F 2 (volume.restrict (univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hs : ∀ᵐ z ∂(volume.restrict univ), z ∉ K → h z = 0) :
    cutL hr x₀ Ω hη F h = pullL hr x₀ Ω h := by
  apply Lp.ext
  filter_upwards [coe_cutL_of_ae hr x₀ Ω hη (ae_eq_refl h), coe_pullL_of_ae hr x₀ Ω (ae_eq_refl h),
    ae_restrict_of_ae (ae_comp_dilz hr x₀ hs)] with x x1 x2 x3
  rw [x1, x2]
  by_cases hz : dilz r x₀ x ∈ K
  · rw [h1 _ hz, one_smul]
  · rw [x3 hz, smul_zero]

/-- If `∇η = 0` on `K` and `h` is supported in `K`, then `h∇η = 0`. -/
theorem crossL_eq_zero {K : Set (EuclideanSpace ℝ (Fin d))} (h1 : ∀ z ∈ K, grad η z = 0)
    {h : L2Ω d univ} (hs : ∀ᵐ z ∂(volume.restrict univ), z ∉ K → h z = 0) :
    crossL hr x₀ Ω hη h = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coe_crossL_of_ae hr x₀ Ω hη (ae_eq_refl h),
    ae_restrict_of_ae (ae_comp_dilz hr x₀ hs)] with x x1 x3
  rw [x1]
  by_cases hz : dilz r x₀ x ∈ K
  · rw [h1 _ hz, smul_zero]; rfl
  · rw [x3 hz, zero_smul]; rfl

end Cutoff

/-- **`v ∈ H¹(ℝ^d)` supported in `K` gives `v(r⁻¹(· - x₀)) ∈ H¹₀(Ω)`** if `x₀ + rK ⊂ Ω`, `K`
compact, and this map is bounded. -/
theorem exists_pullV {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hKc : IsCompact K)
    (hK : ∀ z ∈ K, x₀ + r • z ∈ Ω) :
    ∃ V : H10Ω d univ →L[ℂ] H10Ω d Ω, ∀ v : H10Ω d univ,
      (∀ᵐ z ∂(volume.restrict univ), z ∉ K → valΩ d univ v z = 0) →
      (∀ᵐ z ∂(volume.restrict univ), z ∉ K → gradΩ d univ v z = 0) →
      valΩ d Ω (V v) = pullL hr x₀ Ω (valΩ d univ v) ∧
      gradΩ d Ω (V v) = (r : ℂ)⁻¹ • pullL hr x₀ Ω (gradΩ d univ v) := by
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_cutoffΩ hKc
    (hΩ.preimage (f := fun z => x₀ + r • z) (by fun_prop)) hK
  have hη := IsTestFunΩ.ofReal h1 h2 (subset_univ _)
  have hs : ∀ z ∈ tsupport fun z => (η z : ℂ), x₀ + r • z ∈ Ω := fun z hz =>
    h3 (tsupport_comp_subset Complex.ofReal_zero η hz)
  have hη1 : ∀ z ∈ K, (η z : ℂ) = 1 := fun z hz => by rw [(h4 z hz).1, Complex.ofReal_one]
  have hη2 : ∀ z ∈ K, grad (fun z => (η z : ℂ)) z = 0 := fun z hz => by
    ext i
    rw [grad, PiLp.toLp_apply, IsTestFunΩ.fderiv_ofReal (h1.differentiable (by simp)),
      (h4 z hz).2]
    simp
  refine ⟨cutV hr x₀ Ω hη hs, fun v hv1 hv2 => ⟨?_, ?_⟩⟩
  · rw [valΩ_cutV, cutL_eq_pullL hr x₀ Ω hη hη1 hv1]
  · rw [gradΩ_cutV, crossL_eq_zero hr x₀ Ω hη hη2 hv1, cutL_eq_pullL hr x₀ Ω hη hη1 hv2,
      smul_zero, zero_add]

/-! ### The change of variables in the weak formulation -/

/-- A test function `φ` on `Ω` is `ψ(r⁻¹(· - x₀))` for the test function `ψ(z) = φ(x₀ + rz)`. -/
theorem IsTestFunΩ.exists_dilz {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : IsTestFunΩ Ω φ) : ∃ ψ : EuclideanSpace ℝ (Fin d) → ℂ, IsTestFunΩ univ ψ ∧
      (∀ x, φ x = ψ (dilz r x₀ x)) ∧ ∀ x, grad φ x = (r : ℂ)⁻¹ • grad ψ (dilz r x₀ x) := by
  have h1 : ContDiff ℝ 1 fun z => φ (x₀ + r • z) :=
    hφ.contDiff.comp (by fun_prop)
  have h2 : ∀ x, φ x = φ (x₀ + r • dilz r x₀ x) := fun x => by rw [add_smul_dilz hr]
  refine ⟨fun z => φ (x₀ + r • z), ⟨h1, ?_, subset_univ _⟩, h2, fun x => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (hφ.hasCompactSupport.isCompact.image (continuous_dilz r x₀)) fun z hz => ?_
    exact ⟨x₀ + r • z, subset_tsupport _ hz, dilz_add_smul hr x₀ z⟩
  · rw [← grad_comp_dilz (h1.differentiable one_ne_zero) r x₀ x, ← funext h2]

/-- If `-div q = k` on `ℝ^d`, then `-div(r⁻¹q(r⁻¹(· - x₀))) = r⁻²k(r⁻¹(· - x₀))` on `Ω`. -/
theorem pullL_weak {r : ℝ} (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {q : L2Ωvec d univ} {k : L2Ω d univ}
    (h : ∀ w : H10Ω d univ, ⟪gradΩ d univ w, q⟫_ℂ = ⟪valΩ d univ w, k⟫_ℂ) (w : H10Ω d Ω) :
    ⟪gradΩ d Ω w, (r : ℂ)⁻¹ • pullL hr x₀ Ω q⟫_ℂ
      = ⟪valΩ d Ω w, ((r : ℂ) ^ 2)⁻¹ • pullL hr x₀ Ω k⟫_ℂ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set Λ : WithLp 2 (L2Ω d Ω × L2Ωvec d Ω) →L⋆[ℂ] ℂ :=
    (innerSLFlip ℂ ((r : ℂ)⁻¹ • pullL hr x₀ Ω q)).comp (WithLp.sndL 2 ℂ (L2Ω d Ω) (L2Ωvec d Ω)) -
      (innerSLFlip ℂ (((r : ℂ) ^ 2)⁻¹ • pullL hr x₀ Ω k)).comp
        (WithLp.fstL 2 ℂ (L2Ω d Ω) (L2Ωvec d Ω)) with hΛ
  have hval : ∀ p : WithLp 2 (L2Ω d Ω × L2Ωvec d Ω),
      Λ p = ⟪(WithLp.ofLp p).2, (r : ℂ)⁻¹ • pullL hr x₀ Ω q⟫_ℂ
        - ⟪(WithLp.ofLp p).1, ((r : ℂ) ^ 2)⁻¹ • pullL hr x₀ Ω k⟫_ℂ := fun p => rfl
  have h0 : ∀ p ∈ testGraphΩ d Ω, Λ p = 0 := by
    rintro p ⟨φ, h1, h2, h3, e1, e2⟩
    have hφ : IsTestFunΩ Ω φ := ⟨h1, h2, h3⟩
    obtain ⟨ψ, hψ, hφψ, hgrad⟩ := hφ.exists_dilz hr x₀
    have key := h (ofTestΩ hψ)
    rw [inner_L2Ωvec_eq, inner_L2Ω_eq] at key
    have k1 : ∫ z in univ, ⟪gradΩ d univ (ofTestΩ hψ) z, q z⟫_ℂ = ∫ z, ⟪grad ψ z, q z⟫_ℂ := by
      rw [← setIntegral_univ (f := fun z => ⟪grad ψ z, q z⟫_ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [coe_gradΩ_ofTestΩ hψ] with z hz
      rw [hz]
    have k2 : ∫ z in univ, conj (valΩ d univ (ofTestΩ hψ) z) * k z = ∫ z, conj (ψ z) * k z := by
      rw [← setIntegral_univ (f := fun z => conj (ψ z) * k z)]
      refine integral_congr_ae ?_
      filter_upwards [coe_valΩ_ofTestΩ hψ] with z hz
      rw [hz]
    rw [k1, k2] at key
    have eq1 : ⟪(WithLp.ofLp p).2, pullL hr x₀ Ω q⟫_ℂ
        = (r : ℂ)⁻¹ * (r ^ d • ∫ z, ⟪grad ψ z, q z⟫_ℂ) := by
      rw [← integral_comp_dilz hr x₀ fun z => ⟪grad ψ z, q z⟫_ℂ, ← integral_const_mul,
        inner_L2Ωvec_eq]
      refine Eq.trans (integral_congr_ae ?_)
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => ?_)
      · filter_upwards [e2, coe_pullL_of_ae hr x₀ Ω (ae_eq_refl q)] with x hx hx'
        rw [hx, hx', hgrad, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      · have h := hgrad x
        rw [hφ.grad_eq_zero_of_notMem hx, eq_comm, smul_eq_zero] at h
        rw [h.resolve_left (inv_ne_zero hr'), inner_zero_left, mul_zero]
    have eq2 : ⟪(WithLp.ofLp p).1, pullL hr x₀ Ω k⟫_ℂ = r ^ d • ∫ z, conj (ψ z) * k z := by
      rw [← integral_comp_dilz hr x₀ fun z => conj (ψ z) * k z, inner_L2Ω_eq]
      refine Eq.trans (integral_congr_ae ?_)
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => ?_)
      · filter_upwards [e1, coe_pullL_of_ae hr x₀ Ω (ae_eq_refl k)] with x hx hx'
        rw [hx, hx', hφψ]
      · rw [← hφψ, hφ.eq_zero_of_notMem hx, map_zero, zero_mul]
    rw [hval, inner_smul_right, inner_smul_right, eq1, eq2, key]
    ring
  have := eq_zero_of_testGraphΩ Λ h0 w
  rwa [hval, sub_eq_zero] at this

/-! ### The change of variables in time -/

/-- **Rescaling in time.**  Let `u` have the distributional derivative `g` on `(0,1)`, and let
both vanish outside `(1/8,7/8)`.  Extended by zero they satisfy `u' = g` on `ℝ`, so that
`t ↦ u(c⁻¹t)` has the distributional derivative `c⁻¹g(c⁻¹t)`, on `(0,1)` in particular. -/
theorem HasWeakDeriv.comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u g : ℝ → E}
    (h : HasWeakDeriv u g) (hu : ∀ s ∉ Ioo (1 / 8 : ℝ) (7 / 8), u s = 0)
    (hg : ∀ s ∉ Ioo (1 / 8 : ℝ) (7 / 8), g s = 0) {c : ℝ} (hc : 0 < c) :
    HasWeakDeriv (fun t => u (t / c)) (fun t => c⁻¹ • g (t / c)) := by
  intro φ hφ hφc hφs
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  -- a cut-off function in time
  let θ : ContDiffBump (1 / 2 : ℝ) := ⟨2 / 5, 9 / 20, by norm_num, by norm_num⟩
  have hθ1 : ∀ s ∈ Ioo (1 / 8 : ℝ) (7 / 8), θ =ᶠ[𝓝 s] fun _ => 1 := fun s hs => by
    refine θ.eventuallyEq_one_of_mem_ball ?_
    change s ∈ Metric.ball (1 / 2 : ℝ) (2 / 5)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφc' : ContDiff ℝ ∞ fun s => φ (c * s) := hφ.comp (contDiff_const.mul contDiff_id)
  have hd : ∀ s, HasDerivAt (fun s => φ (c * s)) (c * deriv φ (c * s)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h2 := (hφd (c * s)).hasDerivAt.scomp s h1
    rwa [smul_eq_mul] at h2
  have key := h (fun s => θ s * φ (c * s)) (θ.contDiff.mul hφc') θ.hasCompactSupport.mul_right
    ((tsupport_mul_subset_left).trans (by
      rw [θ.tsupport_eq]
      change Metric.closedBall (1 / 2 : ℝ) (9 / 20) ⊆ _
      rw [Real.closedBall_eq_Icc]
      exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hsub : ∀ {w : ℝ → E}, (∀ s ∉ Ioo (1 / 8 : ℝ) (7 / 8), w s = 0) → ∀ s ∉ Ioo (0 : ℝ) 1,
      w s = 0 := fun hw s hs => hw s fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
  have e1 : ∫ s in Ioo 0 1, deriv (fun s => θ s * φ (c * s)) s • u s
      = ∫ s, (c * deriv φ (c * s)) • u s := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1)
      fun s hs => by rw [hsub hu s hs, smul_zero])
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    by_cases hs : s ∈ Ioo (1 / 8 : ℝ) (7 / 8)
    · have hev : (fun s => θ s * φ (c * s)) =ᶠ[𝓝 s] fun s => φ (c * s) := by
        filter_upwards [hθ1 s hs] with y hy
        rw [hy, one_mul]
      simp only [hev.deriv_eq, (hd s).deriv]
    · simp only [hu s hs, smul_zero]
  have e2 : ∫ s in Ioo 0 1, (θ s * φ (c * s)) • g s = ∫ s, φ (c * s) • g s := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1)
      fun s hs => by rw [hsub hg s hs, smul_zero])
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    by_cases hs : s ∈ Ioo (1 / 8 : ℝ) (7 / 8)
    · simp only [(hθ1 s hs).self_of_nhds, one_mul]
    · simp only [hg s hs, smul_zero]
  rw [e1, e2] at key
  have hφ0 : ∀ t ∉ Ioo (0 : ℝ) 1, φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hφs h)
  have hφ0' : ∀ t ∉ Ioo (0 : ℝ) 1, deriv φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hφs (tsupport_deriv_subset h))
  have hct : ∀ t : ℝ, c * (t / c) = t := fun t => mul_div_cancel₀ t hc.ne'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hφ0' t ht, zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hφ0 t ht, zero_smul]]
  have f1 : ∫ t, deriv φ t • u (t / c) = ∫ s, (c * deriv φ (c * s)) • u s := by
    have := Measure.integral_comp_div (fun s => deriv φ (c * s) • u s) c
    simp only [hct] at this
    rw [this, abs_of_pos hc, ← integral_smul]
    simp only [mul_smul]
  have f2 : ∫ t, φ t • c⁻¹ • g (t / c) = ∫ s, φ (c * s) • g s := by
    have := Measure.integral_comp_div (fun s => φ (c * s) • c⁻¹ • g s) c
    simp only [hct] at this
    rw [this, abs_of_pos hc, ← integral_smul]
    congr 1
    funext s
    rw [smul_comm (φ (c * s)), smul_inv_smul₀ hc.ne']
  rw [f1, f2, key]

/-! ### Localisation of a solution -/

/-- `U(t)`, `∇U(t)` and `∂ₜU(t) = G(t)` are supported in `K`, and `U(t) = 0`, `∂ₜU(t) = 0` for
`t ∉ (1/8,7/8)`. -/
structure IsLocalised (K : Set (EuclideanSpace ℝ (Fin d))) (U : ℝ → H10Ω d univ)
    (G : ℝ → L2Ω d univ) : Prop where
  time_U : ∀ s ∉ Ioo (1 / 8 : ℝ) (7 / 8), U s = 0
  time_G : ∀ s ∉ Ioo (1 / 8 : ℝ) (7 / 8), G s = 0
  val : ∀ s, ∀ᵐ z ∂(volume.restrict univ), z ∉ K → valΩ d univ (U s) z = 0
  grad : ∀ s, ∀ᵐ z ∂(volume.restrict univ), z ∉ K → gradΩ d univ (U s) z = 0
  dt : ∀ s, ∀ᵐ z ∂(volume.restrict univ), z ∉ K → G s z = 0

section Localise

variable {Ω K : Set (EuclideanSpace ℝ (Fin d))} {𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {F : ℝ → L2Ω d univ} {U : ℝ → H10Ω d univ} {G : ℝ → L2Ω d univ} {Q : ℝ → L2Ωvec d univ}
  {r : ℝ}

/-- `r⁻²h(r⁻²t, r⁻¹(x - x₀))`, the form of `F` and `∂ₜU`. -/
def pullT (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : ℝ → L2Ω d univ) (t : ℝ) : L2Ω d Ω :=
  ((r : ℂ) ^ 2)⁻¹ • pullL hr x₀ Ω (h (t / r ^ 2))

/-- **The parabolic change of variables.**  `U(t,x) = W(s,z)`, `s = r⁻²t`, `z = r⁻¹(x - x₀)`,
solves `∂ₜU - div(𝔟∇U) = F` with `𝔟(t,x) = 𝔅(s,z)`, `F(t,x) = r⁻²G(s,z)`, and
`∂ₜU(t,x) = r⁻²(∂ₛW)(s,z)`. -/
theorem IsWeakSol.localise (h : IsWeakSol univ 𝔟 F U G Q) (hl : IsLocalised K U G)
    (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) (hΩ : IsOpen Ω) (hKc : IsCompact K)
    (hK : ∀ z ∈ K, x₀ + r • z ∈ Ω) :
    ∃ U' : ℝ → H10Ω d Ω,
      IsWeakSol Ω (fun t x => 𝔟 (t / r ^ 2) (dilz r x₀ x)) (pullT hr x₀ Ω F) U' (pullT hr x₀ Ω G)
        (fun t => (r : ℂ)⁻¹ • pullL hr x₀ Ω (Q (t / r ^ 2))) ∧
      ∀ t, valΩ d Ω (U' t) = pullL hr x₀ Ω (valΩ d univ (U (t / r ^ 2))) := by
  obtain ⟨V, hV⟩ := exists_pullV hr x₀ hΩ hKc hK
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hdiv : Continuous fun t : ℝ => t / r ^ 2 := continuous_id.div_const _
  have hV1 : ∀ s, valΩ d Ω (V (U s)) = pullL hr x₀ Ω (valΩ d univ (U s)) := fun s =>
    (hV (U s) (hl.val s) (hl.grad s)).1
  have hV2 : ∀ s, gradΩ d Ω (V (U s)) = (r : ℂ)⁻¹ • pullL hr x₀ Ω (gradΩ d univ (U s)) := fun s =>
    (hV (U s) (hl.val s) (hl.grad s)).2
  -- `∂ₛW ∈ L¹(ℝ;L²(ℝ^d))` after the extension by zero in time
  have hGi : Integrable G := by
    refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h.integrableOn
    by_contra hs'
    exact hs (hl.time_G s fun h' => hs' ⟨by linarith [h'.1], by linarith [h'.2]⟩)
  have hGi1 : Integrable fun t => (r ^ 2)⁻¹ • G (t / r ^ 2) :=
    (hGi.comp_div hr2.ne').smul (r ^ 2)⁻¹
  have hGi2 : Integrable (pullT hr x₀ Ω G) :=
    ((pullL hr x₀ Ω).integrable_comp (hGi.comp_div hr2.ne')).smul ((r : ℂ) ^ 2)⁻¹
  have hFc : Continuous (pullT hr x₀ Ω F) :=
    ((pullL hr x₀ Ω).continuous.comp (h.continuous_F.comp hdiv)).const_smul ((r : ℂ) ^ 2)⁻¹
  have hQc : Continuous fun t => (r : ℂ)⁻¹ • pullL hr x₀ Ω (Q (t / r ^ 2)) :=
    ((pullL hr x₀ Ω).continuous.comp (h.continuous_Q.comp hdiv)).const_smul (r : ℂ)⁻¹
  refine ⟨fun t => V (U (t / r ^ 2)), ⟨V.continuous.comp (h.continuous_U.comp hdiv),
    hFc, hQc, ?_, ?_, ?_,
    fun t => ?_, fun t w => ?_⟩, fun t => hV1 _⟩
  · simp only [zero_div, h.zero, map_zero]
  · exact hGi2.integrableOn
  · have h1 := HasWeakDeriv.comp_div h.hasWeakDeriv
      (fun s hs => by rw [hl.time_U s hs, map_zero]) hl.time_G hr2
    have h2 := HasWeakDeriv.map h1
      (integrableOn_of_continuousOn_Icc (h.continuous_val.comp hdiv).continuousOn)
      hGi1.integrableOn ((pullL hr x₀ Ω).restrictScalars ℝ)
    have e1 : (fun t => valΩ d Ω (V (U (t / r ^ 2))))
        = fun t => ((pullL hr x₀ Ω).restrictScalars ℝ) (valΩ d univ (U (t / r ^ 2))) :=
      funext fun t => hV1 _
    have e2 : pullT hr x₀ Ω G
        = fun t => ((pullL hr x₀ Ω).restrictScalars ℝ) ((r ^ 2)⁻¹ • G (t / r ^ 2)) := by
      funext t
      rw [map_smul, pullT, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      exact Complex.coe_smul _ _
    rw [e1, e2]
    exact h2
  · rw [hV2]
    filter_upwards [Lp.coeFn_smul (r : ℂ)⁻¹ (pullL hr x₀ Ω (Q (t / r ^ 2))),
      Lp.coeFn_smul (r : ℂ)⁻¹ (pullL hr x₀ Ω (gradΩ d univ (U (t / r ^ 2)))),
      coe_pullL_of_ae hr x₀ Ω (h.flux (t / r ^ 2)),
      coe_pullL_of_ae hr x₀ Ω (ae_eq_refl (gradΩ d univ (U (t / r ^ 2))))] with x x1 x2 x3 x4
    rw [x1, x2, Pi.smul_apply, Pi.smul_apply, x3, x4, smul_comm]
  · rw [pullL_weak hr x₀ (h.weak (t / r ^ 2)) w, map_sub, smul_sub]
    rfl

/-- **`∂ₜU ∉ L²(0,1;L²(Ω))`**: by the change of variables
`∫₀¹ ‖∂ₜU(t)‖² dt = r^{d-2} ∫₀^{r⁻²} ‖∂ₛW(s)‖² ds = r^{d-2} ∫₀¹ ‖∂ₛW(s)‖² ds`. -/
theorem not_memLp_pull (hl : IsLocalised K U G) (hr : 0 < r) (hr1 : r ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hK : ∀ z ∈ K, x₀ + r • z ∈ Ω)
    (hGi : IntegrableOn G (Ioo 0 1)) (hG : ¬ MemLp G 2 (volume.restrict (Ioo 0 1))) :
    ¬ MemLp (pullT hr x₀ Ω G) 2 (volume.restrict (Ioo 0 1)) := by
  intro h
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr2' : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hn : ∀ t, ‖pullT hr x₀ Ω G t‖ ^ 2
      = ((r ^ 2)⁻¹ ^ 2 * r ^ d) * ‖G (t / r ^ 2)‖ ^ 2 := fun t => by
    rw [pullT, norm_smul, mul_pow, norm_pullL_sq hr x₀ hK (hl.dt _), norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc]
  have h1 : Integrable ((Ioo (0 : ℝ) 1).indicator fun t => ‖pullT hr x₀ Ω G t‖ ^ 2) :=
    (integrable_indicator_iff measurableSet_Ioo).2
      ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)
  refine hG ((memLp_two_iff_integrable_sq_norm hGi.aestronglyMeasurable).2 ?_)
  have h2 := (h1.comp_mul_left' hr2.ne').const_mul ((r ^ 2)⁻¹ ^ 2 * r ^ d)⁻¹
  refine IntegrableOn.congr_fun h2.integrableOn (fun s hs => ?_) measurableSet_Ioo
  have hs' : r ^ 2 * s ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hr2 hs.1, (mul_le_of_le_one_left hs.1.le hr2').trans_lt hs.2⟩
  simp only [indicator_of_mem hs', hn, mul_div_cancel_left₀ s hr2.ne']
  exact inv_mul_cancel_left₀ (by positivity) _

end Localise

end LionsC12
