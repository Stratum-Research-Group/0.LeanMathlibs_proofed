import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslateNormalizedBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitsSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem span_span_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) (T : Set K) : span ξ (span R T) = span ξ T := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (span_subset_span_of_le h)
  · exact span_mono (subset_span R T)

theorem exists_finite_span_eq (hV : VarietyProperties vk) (hId : IdealSheafProperties vk) {J : IdealSheaf vk K} (hVv : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R : Subalgebra vk.integer K}
    (hR : R ∈ V) : ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = span R T ∧ J R ⊆ R ∧
      span R (J R) = J R := by
  obtain ⟨hsub, hspan, T, hT, ⟨f, hf, -⟩, hJT⟩ := hId.at_pt (isOpenSubspace_self hV hVv) hJ hR
  refine ⟨T, hT, ⟨f, hf⟩, fun x hx => hsub (by rw [hJT]; exact subset_span R T hx), hJT, hsub, hspan⟩

theorem exists_center_of_isGaussPoint (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (hV : VarietyProperties vk) (c : PresentationChain F V)
    (hVv : IsSeparatedVariety V) (hI : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (hg : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenter R ∧ ∃ l, c.IsPresentationWordAt R l ∧ MapsCoeffsInto (expansionOfList l).τ R ∧ ∃ ξ ∈ V, η.HasCenter ξ ∧ R ≤ ξ ∧
      ∀ f ∈ R, η.v f = gaussNorm w.v ((expansionOfList l).τ f) := by
  obtain ⟨R, hRV, hwR, hRη, -, l, hl, hf⟩ := hg
  have hK := mapsCoeffsInto_of_isPresentationWordAt hA hC hVv hI hRV hl
  have h1 : ∀ f ∈ R, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isBoundedMulSeminorm_toFun_of_hasCenter hwR) (hK f hf')).2.1
  obtain ⟨ξ, hξ, hηξ⟩ := hP.cen_ex hRη h1
  obtain ⟨hξV, hRξ⟩ := (hV.gen hVv hRV).1 hξ
  exact ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩

theorem exists_eq_norm_and_le_norm_of_le (hV : VarietyProperties vk) (hId : IdealSheafProperties vk) (hP : ValuationPointProperties vk) {J : IdealSheaf vk K} (hVv : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J)
    {R ξ : Subalgebra vk.integer K} (hR : R ∈ V) (hξ : ξ ∈ V) (hRξ : R ≤ ξ) {η : SeminormPoint vk K} (hη : η.HasCenter ξ) :
    (∃ g ∈ J R, idealNorm V J η = η.v g) ∧ ∀ f ∈ J R, η.v f ≤ idealNorm V J η := by
  obtain ⟨T, hT, hTne, hTR, hJT, hJR, -⟩ := exists_finite_span_eq hV hId hVv hJ hR
  have hJξ : J ξ = span ξ T := by rw [hId.gen hVv hJ hR hξ hRξ, hJT, span_span_of_le hRξ]
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hξ hη hT hTne (fun x hx => hRξ (hTR hx)) hJξ
  refine ⟨⟨g, by rw [hJT]; exact subset_span R T hgT, hg⟩, fun f hf => hle f ?_⟩
  rw [hId.gen hVv hJ hR hξ hRξ]
  exact subset_span ξ _ hf

theorem exists_eq_norm_and_le_norm (hV : VarietyProperties vk) (hId : IdealSheafProperties vk) (hP : ValuationPointProperties vk) {J : IdealSheaf vk K} (hVv : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J)
    {R : Subalgebra vk.integer K} (hR : R ∈ V) {w : SeminormPoint vk K} (hw : w.HasCenter R) :
    (∃ g ∈ J R, idealNorm V J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm V J w := by
  obtain ⟨T, hT, hTne, hTR, hJT, -, -⟩ := exists_finite_span_eq hV hId hVv hJ hR
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hR hw hT hTne hTR hJT
  exact ⟨⟨g, by rw [hJT]; exact subset_span R T hgT, hg⟩, hle⟩

theorem exists_isStrictlyStable_ge_and_norm_eq (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (hId : IdealSheafProperties vk)
    (hS : StabilityProperties vk) (c : PresentationChain F V) (hVv : IsSeparatedVariety V) (hI : F.G.IsCoveredByHomogeneousCharts V) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf V J)
    (hcos : IsCosupportedIn V J (pullback F.X F.π)) :
    ∃ Jst, IsStrictlyStable c V Jst ∧ c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
      ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η := by
  obtain ⟨Jst, hsi, hsub, -⟩ := hS.stab c hVv hI hJ
  have hinv := ((hS.sinv c hVv hI).mp hsi).1
  refine ⟨Jst, hsi, ⟨⟨hsi.1, hinv.2.1, fun R hR x hx => ?_⟩, hinv.2.2⟩, fun R hR => (hsub R hR).1, ?_⟩
  · obtain ⟨hxR, n, hn⟩ := hcos R hR hx
    exact ⟨hxR, n, span_mono (hsub R hR).1 hn⟩
  · intro w _ η hg
    obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := exists_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
    have hDD := (hsub R hRV).2 l hl
    obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := exists_eq_norm_and_le_norm_of_le hV hId hP hVv hJ hRV hξV hRξ hηξ
    obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := exists_eq_norm_and_le_norm hV hId hP hVv hsi.1 hRV hwR
    obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_span_eq hV hId hVv hJ hRV
    have hν := hG.isBoundedMulSeminorm_toFun_of_hasCenter hwR
    have h1 : 0 ≤ idealNorm V J η := by rw [ht1]; exact η.nonneg _
    have h2 : 0 ≤ idealNorm V Jst w := by rw [ht2]; exact w.nonneg _
    apply le_antisymm
    · rw [ht2]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (expansionOfList l).τ hν hK hJR h1).mp (fun f hf' => by
        rw [← hf f (hJR hf')]; exact hle1 f hf')
      rw [← hDD] at this
      exact this g1 hg1
    · rw [ht1, hf g0 (hJR hg0)]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (expansionOfList l).τ hν hK hJR h2).mpr (fun g hg => by rw [← hDD] at hg; exact hle2 g hg)
      exact this g0 hg0

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
