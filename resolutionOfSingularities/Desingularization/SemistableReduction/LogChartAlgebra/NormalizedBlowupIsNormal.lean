import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupPrincipalization
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spec_chart_of_common_dominating (hb : SubalgebraSpectrumProperties k) {R O R₁ R₂ : Subalgebra k K} {T : Set K} {s₁ s₂ : K}
    (hs₁ : s₁ ∈ T) (hs₂ : s₂ ∈ T) (h₁ : R₁ ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T s₁)) (h₂ : R₂ ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T s₂))
    (hO₁ : Desingularization.LogRegularModels.Dominates O R₁) (hO₂ : Desingularization.LogRegularModels.Dominates O R₂) (hs10 : s₁ ≠ 0) (hs20 : s₂ ≠ 0) :
    R₁ ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T s₂) := by
  have hB₁ := le_of_mem_spec h₁
  have hB₂ := le_of_mem_spec h₂
  have hloc : IsLocalSubalgebra R₁ := (hb.spec_iff.1 h₁).1
  have hn : IsNormal R₁ := isNormal_of_mem_spec (isNormal_normalize hb _) h₁
  have a : s₂ / s₁ ∈ R₁ := hB₁ (div_mem_normalizedBlowupChart R s₁ hs₂)
  have b : s₁ / s₂ ∈ R₂ := hB₂ (div_mem_normalizedBlowupChart R s₂ hs₁)
  have hu : Desingularization.LogRegularModels.IsUnitIn O (s₂ / s₁) :=
    ⟨hO₁.1 a, div_ne_zero hs20 hs10, by rw [inv_div]; exact hO₂.1 b⟩
  have hu₁ : Desingularization.LogRegularModels.IsUnitIn R₁ (s₂ / s₁) := isUnit_of_dominates hO₁ a hu
  have c : s₁ / s₂ ∈ R₁ := by
    have := hu₁.2.2
    rwa [inv_div] at this
  have hRR₁ : R ≤ R₁ := (le_normalizedBlowupChart R T s₁).trans hB₁
  have hle : normalizedBlowupChart R T s₂ ≤ R₁ := normalizedBlowupChart_le hb hRR₁ hn fun x hx => by
    have : x / s₂ = x / s₁ * (s₁ / s₂) := by field_simp
    rw [this]
    exact mul_mem (hB₁ (div_mem_normalizedBlowupChart R s₁ hx)) c
  obtain ⟨R'', ⟨h'', hd⟩, -⟩ := hb.centre hloc hle
  have hB'' := le_of_mem_spec h''
  have hn'' : IsNormal R'' := isNormal_of_mem_spec (isNormal_normalize hb _) h''
  have d : s₁ / s₂ ∈ R'' := hB'' (div_mem_normalizedBlowupChart R s₂ hs₁)
  have hu'' : Desingularization.LogRegularModels.IsUnitIn R'' (s₁ / s₂) :=
    isUnit_of_dominates hd d ⟨c, div_ne_zero hs10 hs20, by rw [inv_div]; exact a⟩
  have e : s₂ / s₁ ∈ R'' := by
    have := hu''.2.2
    rwa [inv_div] at this
  have hle' : normalizedBlowupChart R T s₁ ≤ R'' := normalizedBlowupChart_le hb ((le_normalizedBlowupChart R T s₂).trans hB'') hn'' fun x hx => by
    have : x / s₁ = x / s₂ * (s₂ / s₁) := by field_simp
    rw [this]
    exact mul_mem (hB'' (div_mem_normalizedBlowupChart R s₂ hx)) e
  rw [eq_of_mem_spec_of_dominates hb h₁ hle' hd]
  exact h''

theorem isNormalVariety_normalizedBlowup (hb : SubalgebraSpectrumProperties k) (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradingProperties k)
    {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W J) ∧ IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup W J) W ∧ (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup W J, IsPrincipalAt (Desingularization.LogRegularModels.pullback W J) R) ∧
    ∀ {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup W J) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun R' ⟨R, hR, _, _, _, _, _, _, hd⟩ => ⟨R, hR, hd⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hs, hsne, hch, hWe⟩ := hW.1
    have hsub : ∀ A ∈ s, Desingularization.LogRegularModels.spec A ⊆ W := fun A hA x hx => by
      rw [hWe]
      exact Set.mem_biUnion hA hx
    choose! S hS using fun A hA => hJ A (hch A hA) (hsub A hA)
    refine ⟨{B | ∃ A ∈ s, ∃ t ∈ S A, t ≠ 0 ∧ B = normalizedBlowupChart A (S A) t}, ?_, ?_, ?_, ?_⟩
    · refine (hs.biUnion fun A hA => (hS A hA).1.image (normalizedBlowupChart A (S A))).subset ?_
      rintro _ ⟨A, hA, t, ht, -, rfl⟩
      exact Set.mem_biUnion hA ⟨t, ht, rfl⟩
    · obtain ⟨A, hA⟩ := hsne
      obtain ⟨t, ht, ht0⟩ := (hS A hA).2.2.1
      exact ⟨_, A, hA, t, ht, ht0, rfl⟩
    · rintro _ ⟨A, hA, t, -, -, rfl⟩
      exact (isAffineChart_normalizedBlowupChart_and_isInvariant hnf hni hg (hch A hA) (hS A hA).1).1
    · ext R'
      constructor
      · intro h
        obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
        rw [hWe] at hR
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨t, ht, ht0, h1⟩ :=
          exists_mem_spec_normalizedBlowupChart hb hv hW (hsub A hA) (hS A hA).2.2.2 h ((le_of_mem_spec hRA).trans hd.1)
        exact Set.mem_iUnion₂.2 ⟨_, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩
      · intro h
        obtain ⟨B, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩ := Set.mem_iUnion₂.1 h
        exact (mem_normalizedBlowup_of_mem_spec_chart hb (hsub A hA) (hS A hA).2.2.2 ht ht0 h1).1
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
    obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
    have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
    subst e
    obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
    obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_and_le_iff_of_spanIn_eq hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
    obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_and_le_iff_of_spanIn_eq hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
    have k₁' := mem_spec_chart_of_common_dominating hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
    have hOl : IsLocalSubalgebra O := (hb.val hO).1
    exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩
  · rintro O hO ⟨R, hR, hd⟩
    obtain ⟨hOl, hOn, hOp⟩ := hb.val hO
    obtain ⟨-, -, T, hTf, ⟨f, hfT, -⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
    obtain ⟨g, -, hg⟩ := hOp T hTf ⟨f, hfT⟩
    exact exists_mem_normalizedBlowup_dominated hb hv hi hW hJ hR hOl hOn hd ⟨g, by rw [hT, spanIn_spanIn hd.1]; exact hg⟩
  · rintro R' ⟨R, hR, j, hj, hj0, N, rfl, hN, hd⟩
    have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
    refine ⟨j, Set.Subset.antisymm ?_ ?_⟩
    · unfold Desingularization.LogRegularModels.pullback Desingularization.LogRegularModels.spanIn
      intro x hx
      refine Submodule.span_le.2 ?_ hx
      rintro y ⟨R₀, hR₀, hd₀, hy⟩
      have e : R₀ = R := hv.dom_eq hW hR₀ hR hloc hd₀ hd
      subst e
      have : y / j ∈ R' :=
        le_of_mem_spec hN (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
      exact Submodule.mem_span_singleton.2
        ⟨⟨y / j, this⟩, by show y / j * j = y; exact div_mul_cancel₀ y hj0⟩
    · unfold Desingularization.LogRegularModels.pullback Desingularization.LogRegularModels.spanIn
      intro x hx
      exact Submodule.span_mono (Set.singleton_subset_iff.2
        (show j ∈ {f | ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R ∧ f ∈ J R} from ⟨R, hR, hd, hj⟩)) hx
  · intro j G hGW hGJ R' h
    obtain ⟨s, -, hch, hWe⟩ := hv.inv_cover hW hGW
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
    have hR' := hR
    rw [hWe] at hR'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hsub : Desingularization.LogRegularModels.spec A ⊆ W := fun x hx => by
      rw [hWe]
      exact Set.mem_biUnion hA hx
    obtain ⟨S, hSf, hgen, hhom, -, -⟩ := hi.inv_fin hJ hGJ (hch A hA).1 (hch A hA).2 hsub
    obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart hb hv hW hsub hgen.2 h ((le_of_mem_spec hRA).trans hd.1)
    have hc := isAffineChart_normalizedBlowupChart_and_isInvariant hnf hni hg (s := t) (hch A hA).1 hSf
    exact ⟨normalizedBlowupChart A S t, hc.1, hc.2 G (hch A hA).2 hhom (hhom t ht), h1,
      fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_chart hb hsub hgen.2 ht ht0 h'').1⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
