import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdditivityFromReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w w'

def ExistsExpansionOfNaturalFixingUnits (p : ℕ) [Fact p.Prime] (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : BaseLogLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    (G : NaturalPolydiscChart p B N S₁), 1 ≤ N → ∃ τL : LocalTranslation p C r' nB, IsTauOfNaturalChart G τL ∧ IdentityOnZeroSection τL ∧ FixesTorsorCoords B τL ∧ FixesUnusedVars τL

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

structure NaturalLiftDatum {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) (N : ℕ) (S₁ : Type w)
    [CommRing S₁] extends NaturalPolydiscChart p B N S₁
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MoveRespectsSimilarity (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) {l : ℕ} (j₁ j₂ jβ₁ jβ₂ : SB →+* WittVector p O)
    (τ₁ τ₂ β : Fin nB → O) (g₁ g₂ : Fin l → WittVector p O),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₁ τ₁ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂ → (∀ i, V.v (β i) ≤ 1) →
    (∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w) →
    (∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w) →
    IsSimilar V CB N j₁ j₂ g₁ g₂ (V.v (∏ i, τ₁ i ^ CB.α i)) → IsMoveLift V CB N j₁ β jβ₁ → IsMoveLift V CB N j₂ β jβ₂ →
    IsDistinguished V (jβ₁ (CB.definingEquation p)) → IsDistinguished V (jβ₂ (CB.definingEquation p)) → IsSimilar V CB N jβ₁ jβ₂ g₁ g₂ (V.v (∏ i, τ₁ i ^ CB.α i))

variable {n nB l r' : ℕ}

def IsMonomialBaseLift {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} (B : BaseLogLift p CB l C) : Prop :=
  ∀ a, ∀ i ∉ C.xs, B.av a i = 0

def AdditiveReductionOfMoveSimilarity (V : PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → NearIffReductionEq V n S → MoveLiftAdditive V nB SB → MoveRespectsSimilarity V nB SB → MoveLiftExists V nB SB →
    ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : BaseLogLift p CB l C) (N : ℕ) (τL : LocalTranslation p C r' nB),
      1 ≤ N → IsMonomialBaseLift B → FixesUnusedVars τL → IsRigidAt V B N → MoveIsPointWithReduction V B N τL → AdditivityOnReductions V τL

def PointsOfNaturalLiftOfBaseInvariant (V : PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (B : BaseLogLift p CB l C) (N : ℕ)
    (S₁ : Type w) [CommRing S₁] (G : NaturalPolydiscChart p B N S₁) (τL : LocalTranslation p C r' nB), 1 ≤ N → IsTauOfNaturalChart G τL → FixesTorsorCoords B τL →
    HasPointLifts V G → MoveIsPointWithReduction V B N τL

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
