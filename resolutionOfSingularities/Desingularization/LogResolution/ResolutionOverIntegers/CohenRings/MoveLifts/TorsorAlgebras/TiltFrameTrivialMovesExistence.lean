import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DeltaAtBoundaryPointsBound
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsTiltFrameWithMonomialPullbackTrivialMoves_of (Vp : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    [Desingularization.LogResolution.FFiniteCharPos κ] (hTC : ExistsDictionaryInputTrivialMoves Vp Λ κ) (hDict : ExistsDictionaryOfTrivialMoveInput Vp Λ κ) (hMono : InvertibleMonomialPullbackIsMonomial Vp Λ κ)
    (hΔ : ExistsDeltaAtBoundaryPoints p Λ κ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ) : ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ := by
  intro red m t KV _ _ _ j F V Tv r₀ hred hprem hwin hconn
  obtain ⟨I, hprime⟩ := hTC red t F V Tv r₀ hred hprem hwin hconn
  have hr : 2 ≤ r₀ := two_le_of_existsDeltaAtBoundaryPoints Vp hΔ red t F V Tv r₀ hred hprem hwin hconn
  obtain ⟨dict, hl, htb, homr, homY, htorY, hfib⟩ := hDict red t F V Tv r₀ I hred hprem hwin hconn hr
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
    monoPull := hMono hZ red t F (fun _ => True) V Tv r₀ I.FV I.tiltData hExistsWittBase hprem.1 hprem.2.1 hwin I.FV_X I.FV_G
      I.FV_π I.FV_p hprime }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
