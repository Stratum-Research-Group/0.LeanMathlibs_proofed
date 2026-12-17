import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductIdealPrincipality
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_frame_space_eq_normalizedBlowup (hE : ExistsLocalization k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (A : LocalizedFrame k) (J : IdealSheaf k A.K) (hJ : A.IsStable J) :
    ∃ (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), F'.X = normalizedBlowup A.space J ∧
      BallAppending.IsLocalization A.F F' A.c c' J := by
  have hv := hN.var A.F.var hJ.1.1
  obtain ⟨F', c', hX, hL, pp⟩ := hE A J (normalizedBlowup A.space J) hJ (isOpenIn_self hV hv.1) ⟨⊤, hV.top hv.1⟩
    (hv.2.2.2 A.F.G A.F.inv hJ.1.2.1)
  exact ⟨F', c', pp, hX, hL⟩

def StrictResolutionAboveRank (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (s : ℕ) : Prop :=
  ∃ I, A.IsStable I ∧ IsIsoOffLocus A φ I ∧ ∀ ξ r, s + 1 < r → IsStratumGenericPoint A φ ξ r → ∀ R ∈ normalizedBlowup A.space I, R ≤ ξ → GlobalPresentations.IsSimpleNormalCrossingsAt A.boundaryIdeal R

theorem descend_of_isIsoOffLocus (hK : LocalizationPreservesProperties k) (hM : ModelIsBlowupOfFrame k) (A : LocalizedFrame k) {N : ℕ} (φ J : IdealSheaf k A.K) (E : Fin N → IdealSheaf k A.K)
    (s : ℕ) (hP : IsBoundaryComponentIdeals A φ E) (hJ : IsIsoOffLocus A φ J) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X)
    (pp : BoundaryIdealPrincipal F') (hL : BallAppending.IsLocalization A.F F' A.c c' J) (hX : F'.X = normalizedBlowup A.space J)
    (hG : StrictResolutionAboveRank (withFrame A F' c' pp) (pullback A.space φ) s) : StrictResolutionAboveRank A φ s := by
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
    exact (isSimpleNormalCrossingsAt_congr (hk.2.2.2.2.1 I' R hR hI'.1.1)).1 h

theorem isSimpleNormalCrossingsAt_of_isBoundaryComponentIdeals (A : LocalizedFrame k) {N : ℕ} {φ : IdealSheaf k A.K} {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) :
    ∀ R ∈ A.space, (1 : A.K) ∈ φ R → GlobalPresentations.IsSimpleNormalCrossingsAt A.F.π R := by
  intro R hR h1
  obtain ⟨C, -, hC, -⟩ := hP.loc R hR h1
  exact ⟨C, hC⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolveDeepStrata
