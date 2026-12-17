import Desingularization.SemistableReduction.SeriesFamilies.GaussFormulaNormalizedBlowup
import Desingularization.SemistableReduction.SeriesFamilies.NonUnitsSpan
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem span_span_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) (T : Set K) : Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn ξ T := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (span_mono_subalgebra h)
  · exact span_mono (subset_span R T)

theorem exists_finite_span_eq (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = Desingularization.LogRegularModels.spanIn R T ∧ J R ⊆ R ∧
      Desingularization.LogRegularModels.spanIn R (J R) = J R := by
  obtain ⟨hsub, hspan, T, hT, ⟨f, hf, -⟩, hJT⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ hR
  refine ⟨T, hT, ⟨f, hf⟩, fun x hx => hsub (by rw [hJT]; exact subset_span R T hx), hJT, hsub, hspan⟩

theorem exists_center_le_center_of_isGaussPoint (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hV : NormalVarietyProperties k) (c : PresentationChain F V)
    (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenter R ∧ ∃ l, c.IsPresentationWordAt R l ∧ PreservesCoeffs (composeList l).τ R ∧ ∃ ξ ∈ V, η.HasCenter ξ ∧ R ≤ ξ ∧
      ∀ f ∈ R, η.v f = gaussNorm w.v ((composeList l).τ f) := by
  obtain ⟨R, hRV, hwR, hRη, -, l, hl, hf⟩ := hg
  have hK := preservesCoeffs_composeList_of_isPresentationWordAt hA hC hVv hI hRV hl
  have h1 : ∀ f ∈ R, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR) (hK f hf')).2.1
  obtain ⟨ξ, hξ, hηξ⟩ := hP.cen_ex hRη h1
  obtain ⟨hξV, hRξ⟩ := (hV.gen hVv hRV).1 hξ
  exact ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩

theorem idealNorm_isGreatest_of_hasCenter_of_le (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hP : SeminormPointProperties k) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ V) (hRξ : R ≤ ξ) {η : Desingularization.LogRegularModels.SeminormPoint k K} (hη : η.HasCenter ξ) :
    (∃ g ∈ J R, Desingularization.LogRegularModels.idealNorm V J η = η.v g) ∧ ∀ f ∈ J R, η.v f ≤ Desingularization.LogRegularModels.idealNorm V J η := by
  obtain ⟨T, hT, hTne, hTR, hJT, hJR, -⟩ := exists_finite_span_eq hV hId hVv hJ hR
  have hJξ : J ξ = Desingularization.LogRegularModels.spanIn ξ T := by rw [hId.gen hVv hJ hR hξ hRξ, hJT, span_span_of_le hRξ]
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hξ hη hT hTne (fun x hx => hRξ (hTR hx)) hJξ
  refine ⟨⟨g, by rw [hJT]; exact subset_span R T hgT, hg⟩, fun f hf => hle f ?_⟩
  rw [hId.gen hVv hJ hR hξ hRξ]
  exact subset_span ξ _ hf

theorem idealNorm_isGreatest_of_hasCenter (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hP : SeminormPointProperties k) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.HasCenter R) :
    (∃ g ∈ J R, Desingularization.LogRegularModels.idealNorm V J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ Desingularization.LogRegularModels.idealNorm V J w := by
  obtain ⟨T, hT, hTne, hTR, hJT, -, -⟩ := exists_finite_span_eq hV hId hVv hJ hR
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hR hw hT hTne hTR hJT
  exact ⟨⟨g, by rw [hJT]; exact subset_span R T hgT, hg⟩, hle⟩

theorem exists_isStrictlyStable_idealNorm_eq (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hId : CoherentIdealProperties k)
    (hS : StableIdealSheafProperties k) (c : PresentationChain F V) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    (hcos : Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π)) :
    ∃ Jst, IsStrictlyStable c V Jst ∧ c.IsStable V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
      ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → Desingularization.LogRegularModels.idealNorm V Jst w = Desingularization.LogRegularModels.idealNorm V J η := by
  obtain ⟨Jst, hsi, hsub, -⟩ := hS.stab c hVv hI hJ
  have hinv := ((hS.sinv c hVv hI).mp hsi).1
  refine ⟨Jst, hsi, ⟨⟨hsi.1, hinv.2.1, fun R hR x hx => ?_⟩, hinv.2.2⟩, fun R hR => (hsub R hR).1, ?_⟩
  · obtain ⟨hxR, n, hn⟩ := hcos R hR hx
    exact ⟨hxR, n, span_mono (hsub R hR).1 hn⟩
  · intro w _ η hg
    obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := exists_center_le_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
    have hDD := (hsub R hRV).2 l hl
    obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := idealNorm_isGreatest_of_hasCenter_of_le hV hId hP hVv hJ hRV hξV hRξ hηξ
    obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := idealNorm_isGreatest_of_hasCenter hV hId hP hVv hsi.1 hRV hwR
    obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_span_eq hV hId hVv hJ hRV
    have hν := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR
    have h1 : 0 ≤ Desingularization.LogRegularModels.idealNorm V J η := by rw [ht1]; exact η.nonneg _
    have h2 : 0 ≤ Desingularization.LogRegularModels.idealNorm V Jst w := by rw [ht2]; exact w.nonneg _
    apply le_antisymm
    · rw [ht2]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (composeList l).τ hν hK hJR h1).mp (fun f hf' => by
        rw [← hf f (hJR hf')]; exact hle1 f hf')
      rw [← hDD] at this
      exact this g1 hg1
    · rw [ht1, hf g0 (hJR hg0)]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (composeList l).τ hν hK hJR h2).mpr (fun g hg => by rw [← hDD] at hg; exact hle2 g hg)
      exact this g0 hg0

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
