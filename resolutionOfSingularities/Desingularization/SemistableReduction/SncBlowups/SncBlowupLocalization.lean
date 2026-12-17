import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.ProductIdealPrincipal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_localization_frame_normalizedBlowup (hE : ExistsLocalization k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : BirationalAlgebra.NormalVarietyProperties k) (A : LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : A.IsStable J) :
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'), F'.X = Desingularization.LogRegularModels.normalizedBlowup A.space J ∧
      Cubes.IsFrameLocalization A.F F' A.c c' J := by
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hL, pp⟩ := hE A J (Desingularization.LogRegularModels.normalizedBlowup A.space J) hJ (isOpenSubspace_self hV hv.1) ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hL⟩

def ExistsSncBlowupAboveRank (A : LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (s : ℕ) : Prop :=
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s < r → IsGenericPointOfStratum A φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R

theorem existsSncBlowupAboveRank_of_frameLocalization (hK : LocalizationPreserves k) (hM : ModelAsFrame k) (A : LocalizedFrame k) {N : ℕ} (φ J : Desingularization.LogRegularModels.IdealSheaf k A.K) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K)
    (s : ℕ) (hP : IsSncOffLocus A φ E) (hJ : IsIsoOffLocus A φ J) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X)
    (pp : IsPrincipalUniformizer F') (hL : Cubes.IsFrameLocalization A.F F' A.c c' J) (hX : F'.X = Desingularization.LogRegularModels.normalizedBlowup A.space J)
    (hG : ExistsSncBlowupAboveRank (withFrame A F' c' pp) (Desingularization.LogRegularModels.pullback A.space φ) s) : ExistsSncBlowupAboveRank A φ s := by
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

theorem isRegularWithNormalCrossings_of_isSncOffLocus (A : LocalizedFrame k) {N : ℕ} {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : IsSncOffLocus A φ E) :
    ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := by
  intro R hR h1
  obtain ⟨C, -, hC, -⟩ := hP.loc R hR h1
  exact ⟨C, hC⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
