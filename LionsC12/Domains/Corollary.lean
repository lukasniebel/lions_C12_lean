module

public import LionsC12.Domains.Main

/-!
# Corollary 1.2 of the paper

* `lions_counterexample_open` — Corollary 1.2 on every nonempty open `Ω ⊆ ℝ^d`, `d ≥ 1`: choose
  `x₀ + rK ⊂ Ω` (`exists_scale`), then `ε` in terms of `δ` and `r` (`exists_eps`), and apply
  `domainClauses_of_params`;
* `lions_counterexample_domain` — **Corollary 1.2**, with the statement of
  `LionsC12Challenge.lions_counterexample_domain` character for character (boundedness of `Ω` is
  not needed).
-/

@[expose] public section

noncomputable section

namespace LionsC12

open MeasureTheory Set Filter Topology LionsC12Challenge Real
open scoped InnerProductSpace ComplexConjugate ENNReal

/-- The choice of `ε` in terms of `δ` and `r`. -/
theorem exists_eps (D : Cutoffs) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε / 480 + 2 * |ε| * Cβ D / r < δ := by
  have hCβ : 0 ≤ Cβ D := Cβ_nonneg D
  set ε : ℝ := min 1 (δ * r / (2 * (1 + 2 * Cβ D))) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ * r / (2 * (1 + 2 * Cβ D)) := min_le_right _ _
  refine ⟨ε, hεpos, hε1, ?_⟩
  rw [abs_of_pos hεpos]
  have h1 : ε * (1 + 2 * Cβ D) / r ≤ δ / 2 := by
    have hpos : 0 < 2 * (1 + 2 * Cβ D) := by positivity
    rw [div_le_iff₀ hr]
    calc ε * (1 + 2 * Cβ D) ≤ δ * r / (2 * (1 + 2 * Cβ D)) * (1 + 2 * Cβ D) := by gcongr
      _ = δ / 2 * r := by field_simp
  have h2 : ε / 480 + 2 * ε * Cβ D / r ≤ ε * (1 + 2 * Cβ D) / r := by
    have : ε / 480 ≤ ε / r := by
      apply div_le_div_of_nonneg_left hεpos.le hr
      linarith
    have h3 : ε / r + 2 * ε * Cβ D / r = ε * (1 + 2 * Cβ D) / r := by ring
    linarith
  linarith

/-- **Corollary 1.2 on every nonempty open set** `Ω ⊆ ℝ^d`, `d ≥ 1`. -/
theorem lions_counterexample_open (d : ℕ) (hd : 1 ≤ d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → L2Ω d Ω) (U : ℝ → H10Ω d Ω)
      (U' : ℝ → Hm1Ω d Ω), DomainClauses d Ω δ 𝔟 F U U' := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨x₀, r, hr, hr1, hK⟩ := exists_scale hΩ hΩne (isCompact_boxK n)
  obtain ⟨D⟩ := Cutoffs.nonempty
  obtain ⟨ε, hε, hε1, hεδ⟩ := exists_eps D hδ hr hr1
  obtain ⟨U, -, hU⟩ := domainClauses_of_params D (isBumpFn_bumpE n) (bumpE_ne_zero n)
    (tsupport_bumpE_subset n) hΩ hε hε1 hr hr1 hK hεδ
  exact ⟨_, _, U, _, hU⟩

/-- **Corollary 1.2 of Niebel, arXiv:2608.11194v2**, with the statement of
`LionsC12Challenge.lions_counterexample_domain`. -/
theorem lions_counterexample_domain (d : ℕ) (hd : 1 ≤ d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (𝔟 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → L2Ω d Ω) (U : ℝ → H10Ω d Ω)
      (U' : ℝ → Hm1Ω d Ω),
      Measurable (Function.uncurry 𝔟) ∧
      (∃ lam Λ : ℝ, 0 < lam ∧ ∀ t x, lam ≤ 𝔟 t x ∧ 𝔟 t x ≤ Λ) ∧
      (∀ t x, IsSelfAdjoint (isoCoeff 𝔟 t x)) ∧
      (∃ lam : ℝ, 0 < lam ∧ ∀ t x (ξ : EuclideanSpace ℝ (Fin d)),
        lam * ‖ξ‖ ^ 2 ≤ ⟪isoCoeff 𝔟 t x ξ, ξ⟫_ℝ) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B < δ ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - ContinuousLinearMap.id ℝ _) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal A) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - isoCoeff 𝔟 s x) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal (B * |t - s| ^ (1 / 2 : ℝ))) ∧
      (∀ α : ℝ, 1 / 2 < α → α < 1 → ¬ ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          eLpNorm (fun x => isoCoeff 𝔟 t x - isoCoeff 𝔟 s x) ∞ (volume.restrict Ω)
            ≤ ENNReal.ofReal (C * |t - s| ^ α)) ∧
      ContinuousOn F (Icc 0 1) ∧ MemLp F 2 (volume.restrict (Ioo 0 1)) ∧
      (∀ t, ∀ᵐ x ∂(volume.restrict Ω), (F t x).im = 0) ∧
      ContinuousOn U (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ofH10Ω d Ω (U s)) (U' t) (Icc 0 1) t) ∧
      ContinuousOn U' (Icc 0 1) ∧
      IntegrableOn (fun t => valΩ d Ω (U t)) (Ioo 0 1) ∧
      (∃ g : ℝ → L2Ω d Ω, IntegrableOn g (Ioo 0 1) ∧
        HasWeakDeriv (fun t => valΩ d Ω (U t)) g) ∧
      (∀ t, ∀ᵐ x ∂(volume.restrict Ω), (valΩ d Ω (U t) x).im = 0) ∧
      U 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : H10Ω d Ω,
        U' t w + formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (F t) w) ∧
      IsLionsSolutionΩ d Ω 𝔟 F U ∧
      (∀ W : ℝ → H10Ω d Ω, IsLionsSolutionΩ d Ω 𝔟 F W →
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), W t = U t) ∧
      (¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), U' t = ofL2Ω d Ω (g t)) ∧
      ¬ ∃ g : ℝ → L2Ω d Ω, MemLp g 2 (volume.restrict (Ioo 0 1)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 1)), ∀ w : H10Ω d Ω,
          formΩ d Ω 𝔟 t (U t) w = ofL2Ω d Ω (g t) w := by
  -- the boundedness of `Ω` is not needed
  have _ := hΩb
  obtain ⟨𝔟, F, U, U', h⟩ := lions_counterexample_open d hd Ω hΩ hΩne δ hδ
  exact ⟨𝔟, F, U, U', h⟩

end LionsC12
