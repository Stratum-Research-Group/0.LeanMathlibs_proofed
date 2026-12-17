import Desingularization.SemistableReduction.SncBlowups.SncBlowupLocalization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.exists_localization_frame_normalizedBlowup (hE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : BirationalAlgebra.NormalVarietyProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : A.IsStable J) :
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'), F'.X = Desingularization.LogRegularModels.normalizedBlowup A.space J ∧
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' J := by
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hL, pp⟩ := hE A J (Desingularization.LogRegularModels.normalizedBlowup A.space J) hJ (isOpenSubspace_self hV hv.1) ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hL⟩

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.ExistsSncBlowupAboveRank (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (s : ℕ) : Prop :=
  ∃ I, A.IsStable I ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_frameLocalization (hK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {N : ℕ} (φ J : Desingularization.LogRegularModels.IdealSheaf k A.K) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K)
    (s : ℕ) (hP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E) (hJ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsIsoOffLocus A φ J) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
    (pp : IsPrincipalUniformizer F') (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' J) (hX : F'.X = Desingularization.LogRegularModels.normalizedBlowup A.space J)
    (hG : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.ExistsSncBlowupAboveRank (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) s) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.ExistsSncBlowupAboveRank A φ s := by
  obtain ⟨I', hI', hiso, hResolved⟩ := hG
  obtain ⟨⟨I, hI, hnbl⟩, -⟩ := hM A J F' c' hL hX I' hI'
  have hk := hK A J F' c' pp hL
  obtain ⟨-, hiff, hstr⟩ := hk.2.2.2.2.2.2 N E φ hP hJ
  refine ⟨I, hI, ?_, ?_⟩
  · intro R hR h1
    rw [hnbl]
    have hRX : R ∈ F'.X := hX ▸ hJ R hR h1
    exact hiso R hRX ((hiff R hRX).2 ⟨hR, h1⟩)
  · intro ξ r hsr hξ R hR hle
    have hξX : ξ ∈ F'.X := hX ▸ hJ ξ hξ.1 hξ.2.1
    rw [hnbl] at hR
    have h := hResolved ξ r hsr ((hstr ξ r).2 ⟨hξX, hξ⟩) R hR hle
    exact (isRegularWithNormalCrossings_congr (hk.2.2.2.2.1 I' R hR hI'.1.1)).1 h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.isRegularWithNormalCrossings_of_isSncOffLocus (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {N : ℕ} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E) :
    ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := by
  intro R hR h1
  obtain ⟨C, -, hC, -⟩ := hP.loc R hR h1
  exact ⟨C, hC⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
