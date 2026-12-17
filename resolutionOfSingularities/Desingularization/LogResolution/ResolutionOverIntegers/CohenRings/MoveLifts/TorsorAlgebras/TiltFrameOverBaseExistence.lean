import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPointsBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryWithBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LocalRingDictionary
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsTiltFrameWithMonomialPullbackOverBase_of (Vp : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    [Desingularization.LogResolution.FFiniteCharPos κ] (hWC : ExistsDictionaryInputWithBase Vp Λ κ) (hDict : MoveBallCorrespondence.ExistsDictRelOfLocalRing Vp Λ κ) (hMono : InvertibleMonomialPullbackIsMonomial Vp Λ κ)
    (hΔ : ExistsDeltaAtBoundaryPoints p Λ κ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ) : ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ κ := by
  intro red m t K₀ KV _ _ _ _ _ _ _ _ F₀ l X' V Tv r₀ N hred hprem hsc hbig hac hwin hconn
  obtain ⟨I, hprime, hom⟩ := hWC red t F₀ X' V Tv r₀ N hred hprem hsc hbig hac hwin hconn
  have hFp : X'.F.p = p := X'.pEq.trans F₀.pe
  have hr : 2 ≤ r₀ := two_le_of_existsDeltaAtBoundaryPoints Vp hΔ red t X'.F V Tv r₀ hred
    ⟨hFp, hsc, hprem.2.2.1, hprem.2.2.2.1, hprem.2.2.2.2, hbig, hac⟩
    ⟨hwin.1, hwin.2.1, hwin.2.2.1, trivial, hwin.2.2.2.2⟩ hconn
  obtain ⟨dict, hl, htb, homr, homY, htorY, hfib⟩ := hDict red t X'.F V Tv r₀ _ I hred hac hr hom
  have hExistsWittBase : ExistsWittBase p red t := by
    obtain ⟨e, s, φ, hB⟩ := hred
    exact ⟨inferInstance, inferInstance, e, s, φ, hB⟩
  exact ⟨{
    FV := I.FV
    FV_X := I.FV_X
    FV_G := I.FV_G
    FV_π := I.FV_π
    FV_p := I.FV_p
    tiltData := I.tiltData
    A := I.A
    D := I.D
    tor_eq := I.tor_eq
    r₀_eq := I.r₀_eq
    chain := I.chain
    ib := I.ib
    prod := I.prod
    dict := dict
    lies_eq := fun ζ P => by rw [hl]; exact Iff.rfl
    tball_eq := fun P P' => htb P P'
    om_eq := fun P P' => homr P P'
    omY_eq := fun ζ ζ' => by rw [homY]; exact Iff.rfl
    torY_eq := fun ζ ζ' => by rw [htorY]; exact Iff.rfl
    fibre := hfib
    monoPull := hMono hZ red t X'.F _ V Tv r₀ I.FV I.tiltData hExistsWittBase hFp hsc hwin I.FV_X I.FV_G
      I.FV_π I.FV_p hprime }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
