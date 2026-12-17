import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TorsorDescentData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def RadiusTorsorExists : Prop :=
  ∀ r₀ : ℕ, 0 < r₀ → Nonempty (RadiusTorsorFrame T i r₀)

def ExistsLogResolutionOfCubeTorsor : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ D : RadiusTorsorFrame T i r₀,
    ∃ Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY

def IsDominatedByMonomialsTransitive : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (s t J : IdealSheaf k D.K₂), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) s → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) t →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) J → ∀ w ∈ D.X2.F.normSphere, IsDominatedByMonomials D.X2.F t s w → IsDominatedByMonomials D.X2.F s J w → IsDominatedByMonomials D.X2.F t J w

def DominatedBySelfOfDominatedByOne : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (s : IdealSheaf k D.K₂), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) s →
    ∀ w ∈ D.X2.F.normSphere, IsDominatedByMonomials D.X2.F s unitIdeal w → IsDominatedByMonomials D.X2.F s s w

def DominatedByMonomialsLiftsToRadiusTorsor : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (s J : IdealSheaf k (T.Kf (i+2))), IsStableOnCube V tt B T (i+2) s → IsStableOnCube V tt B T (i+2) J →
    ∀ w ∈ D.X2.F.normSphere, IsDominatedByMonomials (T.X' (i+2)).F s J (restrictToSubfield (K := T.Kf (i+2)) w) → IsDominatedByMonomials D.X2.F (pullFromCube D s) (pullFromCube D J) w

def ExistsLogResolutionOfPrincipalLocus : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∃ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁

def RestrictionShrinksBalls : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc → IsTorsorLogBlowupIdeal D Uc m →
    StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) →
    ∀ (P Q : UntiltPoint V k D.K₂ tt) (P₁ Q₁ : UntiltPoint V k (T.Kf (i+1)) tt) (r : ℝ),
      P ∈ boundaryPoints D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) → 0 < r → r ≤ 1 →
      OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) P P₁ → OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) Q Q₁ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := boundaryIdeal D) (U := normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) (AlgHom.id k D.K₂) P Q
        r.toNNReal true →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) (U := U) (AlgHom.id k (T.Kf (i+1))) P₁ Q₁ r.toNNReal true ∧
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P (algebraMap (T.Kf (i+2)) D.K₂ (T.μ (i+1))) b ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q (algebraMap (T.Kf (i+2)) D.K₂ (T.μ (i+1))) b) ∧
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P D.Tt b ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q D.Tt b)

def UnitBallLiftsToRadiusTorsor : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (U₀ U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂)
    (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U₀ → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U →
    (∃ m₀, IsCoherentIdeal U₀ m₀ ∧ (∀ R ∈ U₀, IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) m₀ R) ∧ IsOpenSubspace U (normalizedBlowup U₀ m₀)) →
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc → IsTorsorLogBlowupIdeal D Uc m →
    IsOpenSubspace W (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) → StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 W →
    ∀ (P Q : UntiltPoint V k D.K₂ tt) (P₁ Q₁ : UntiltPoint V k (T.Kf (i+1)) tt),
      P ∈ boundaryPoints D.X2.F W → Q ∈ boundaryPoints D.X2.F D.X2.F.X → OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) P P₁ → OrderReductionOnBalls.UntiltRestrictsTo (restrictionHom D) Q Q₁ →
      P₁ ∈ boundaryPoints (T.X' (i+1)).F U → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) U₀ P₁ Q₁ →
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P (algebraMap (T.Kf (i+2)) D.K₂ (T.μ (i+1))) b ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q (algebraMap (T.Kf (i+2)) D.K₂ (T.μ (i+1))) b) →
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P D.Tt b ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q D.Tt b) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (boundaryIdeal D) W P Q

def MovesPreserveTorsorTubePoints : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ → LevelUntiltPointsClosedUnderMoves V tt D Y V'' J₁

def ExistsInterpolatingLevelIdeal : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ → LevelUntiltPointsClosedUnderMoves V tt D Y V'' J₁ → ∃ I₀, IsLevelCoveringIdeal V tt D Y Vs I₀

def ExistsMutuallyConstantResolvingIdeal : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ → LevelUntiltPointsClosedUnderMoves V tt D Y V'' J₁ → ∀ I₀, IsLevelCoveringIdeal V tt D Y Vs I₀ →
      ∃ I, IsMutuallyConstantResolvingIdeal V tt D Y V'' I₀ I

def ExistsEqualizingLogBlowupOnTorsor : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ → LevelUntiltPointsClosedUnderMoves V tt D Y V'' J₁ → ∀ I₀, IsLevelCoveringIdeal V tt D Y Vs I₀ →
      ∀ I, IsMutuallyConstantResolvingIdeal V tt D Y V'' I₀ I → ∃ V2s Ay2 As2, IsTorsorLiftData V tt D s₁ N₀ Vc Vc2 V2s Ay2 As2

def ExistsDescendedStableIdeal : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ →
      ∀ V2s Ay2 As2, IsTorsorLiftData V tt D s₁ N₀ Vc Vc2 V2s Ay2 As2 → ∃ XX Ay As, IsDescentData V tt s₁ N₀ Vc Vc2 XX Ay As

def MutuallySeenOnCommonLogBlowup : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (s : IdealSheaf k (T.Kf (i+1))) (U₀ U : PointSpace k (T.Kf (i+1))) (Uc A : PointSpace k (T.Kf (i+2))) (XX : IdealSheaf k (T.Kf (i+2)))
    (u : LocalSeminorm k (T.Kf (i+2))),
    IsStableOnCube V tt B T (i+1) s → IsOpenSubspace U₀ (normalizedBlowup (T.X' (i+1)).F.X s) → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U₀ →
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U →
    (U = U₀ ∨ ∃ m, IsCoherentIdeal U₀ m ∧ (∀ R ∈ U₀, IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) m R) ∧ IsOpenSubspace U (normalizedBlowup U₀ m)) →
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc →
    IsStableOnCube V tt B T (i+2) XX → IsOpenSubspace A (normalizedBlowup (T.X' (i+2)).F.X XX) →
    (∃ m, IsCoherentIdeal Uc m ∧ (∀ R ∈ Uc, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) m R) ∧ IsOpenSubspace A (normalizedBlowup Uc m)) →
    u ∈ (T.X' (i+2)).F.normSphere → (∃ R ∈ A, u.IsCentredAt R) →
    IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X s) u ∧ IsSeenMonomiallyAt (T.X' (i+2)).F (pullToExtension (T.X' (i+1)).F.X s) XX u

def RadiusTorsorProperties : Prop :=
  RadiusTorsorExists T i ∧ ExistsLogResolutionOfCubeTorsor κ V tt T i ∧ IsDominatedByMonomialsTransitive κ V tt T i ∧ DominatedBySelfOfDominatedByOne κ V tt T i ∧ DominatedByMonomialsLiftsToRadiusTorsor κ V tt T i ∧ ExistsLogResolutionOfPrincipalLocus κ V tt T i ∧ RestrictionShrinksBalls κ V tt T i ∧ UnitBallLiftsToRadiusTorsor κ V tt T i ∧ MovesPreserveTorsorTubePoints κ V tt T i ∧ ExistsInterpolatingLevelIdeal κ V tt T i ∧
    ExistsMutuallyConstantResolvingIdeal κ V tt T i ∧ ExistsEqualizingLogBlowupOnTorsor κ V tt T i ∧ ExistsDescendedStableIdeal κ V tt T i ∧ MutuallySeenOnCommonLogBlowup κ V tt T i

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
