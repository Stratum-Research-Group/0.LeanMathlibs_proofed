import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslatesInBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnits
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem spanIn_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) (T : Set K) : spanIn ξ (spanIn R T) = spanIn ξ T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le h)
  · exact spanIn_mono (subset_spanIn R T)

theorem exists_finite_generators_of_isCoherentIdeal (hV : VarietyProperties k) (hId : IdealSheafProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T ∧ J R ⊆ R ∧
      spanIn R (J R) = J R := by
  obtain ⟨hsub, hspan, T, hT, ⟨f, hf, -⟩, hJT⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ hR
  refine ⟨T, hT, ⟨f, hf⟩, fun x hx => hsub (by rw [hJT]; exact subset_spanIn R T hx), hJT, hsub, hspan⟩

theorem exists_center_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    (hVv : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenterOn R ∧ ∃ l, c.IsPresentationWordAt R l ∧ Preserves (wordExpansion l).τ R ∧ ∃ ξ ∈ V, η.HasCenterOn ξ ∧ R ≤ ξ ∧
      ∀ f ∈ R, η.v f = gaussNorm w.v ((wordExpansion l).τ f) := by
  obtain ⟨R, hRV, hwR, hRη, -, l, hl, hf⟩ := hg
  have hK := preserves_wordExpansion_of_isPresentationWordAt hA hC hVv hI hRV hl
  have h1 : ∀ f ∈ R, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR) (hK f hf')).2.1
  obtain ⟨ξ, hξ, hηξ⟩ := hP.cen_ex hRη h1
  obtain ⟨hξV, hRξ⟩ := (hV.gen hVv hRV).1 hξ
  exact ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩

theorem exists_idealNorm_eq_of_le_center (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hP : ValuativePointProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ V) (hRξ : R ≤ ξ) {η : SeminormPoint k K} (hη : η.HasCenterOn ξ) :
    (∃ g ∈ J R, idealNorm V J η = η.v g) ∧ ∀ f ∈ J R, η.v f ≤ idealNorm V J η := by
  obtain ⟨T, hT, hTne, hTR, hJT, hJR, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hR
  have hJξ : J ξ = spanIn ξ T := by rw [hId.gen hVv hJ hR hξ hRξ, hJT, spanIn_spanIn_of_le hRξ]
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hξ hη hT hTne (fun x hx => hRξ (hTR hx)) hJξ
  refine ⟨⟨g, by rw [hJT]; exact subset_spanIn R T hgT, hg⟩, fun f hf => hle f ?_⟩
  rw [hId.gen hVv hJ hR hξ hRξ]
  exact subset_spanIn ξ _ hf

theorem exists_idealNorm_eq_of_hasCenter (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hP : ValuativePointProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) {w : SeminormPoint k K} (hw : w.HasCenterOn R) :
    (∃ g ∈ J R, idealNorm V J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm V J w := by
  obtain ⟨T, hT, hTne, hTR, hJT, -, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hR
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hR hw hT hTne hTR hJT
  exact ⟨⟨g, by rw [hJT]; exact subset_spanIn R T hgT, hg⟩, hle⟩

theorem exists_isStrictlyStable_idealNorm_eq_of_isCosupportedIn (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hId : IdealSheafProperties k)
    (hS : StabilityProperties k) (c : PresentationChain F V) (hVv : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    (hcos : IsCosupportedIn V J (pullback F.X F.π)) :
    ∃ Jst, IsStrictlyStable c V Jst ∧ c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
      ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η := by
  obtain ⟨Jst, hsi, hsub, -⟩ := hS.stab c hVv hI hJ
  have hinv := ((hS.sinv c hVv hI).mp hsi).1
  refine ⟨Jst, hsi, ⟨⟨hsi.1, hinv.2.1, fun R hR x hx => ?_⟩, hinv.2.2⟩, fun R hR => (hsub R hR).1, ?_⟩
  · obtain ⟨hxR, n, hn⟩ := hcos R hR hx
    exact ⟨hxR, n, spanIn_mono (hsub R hR).1 hn⟩
  · intro w _ η hg
    obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := exists_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
    have hDD := (hsub R hRV).2 l hl
    obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := exists_idealNorm_eq_of_le_center hV hId hP hVv hJ hRV hξV hRξ hηξ
    obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := exists_idealNorm_eq_of_hasCenter hV hId hP hVv hsi.1 hRV hwR
    obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hRV
    have hν := hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR
    have h1 : 0 ≤ idealNorm V J η := by rw [ht1]; exact η.nonneg _
    have h2 : 0 ≤ idealNorm V Jst w := by rw [ht2]; exact w.nonneg _
    apply le_antisymm
    · rw [ht2]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hν hK hJR h1).mp (fun f hf' => by
        rw [← hf f (hJR hf')]; exact hle1 f hf')
      rw [← hDD] at this
      exact this g1 hg1
    · rw [ht1, hf g0 (hJR hg0)]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hν hK hJR h2).mpr (fun g hg => by rw [← hDD] at hg; exact hle2 g hg)
      exact this g0 hg0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
