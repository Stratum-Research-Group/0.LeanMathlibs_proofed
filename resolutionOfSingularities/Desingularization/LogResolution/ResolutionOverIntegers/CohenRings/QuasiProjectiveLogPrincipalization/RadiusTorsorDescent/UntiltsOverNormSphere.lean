import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace NormSphereUntiltPoints

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def CubeVariableAndBoundaryNormsConstantAlongMoves : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (s₁ : IdealSheaf k (T.Kf (i+1))) (Vt : PointSpace k (T.Kf (i+1))) (D : RadiusTorsorFrame T i r₀) Vc Y sY,
    IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    IsCoherentIdeal Y (cubeVariableIdeal D) ∧ D.X2.F.G.IsHomogeneousIdeal Y (cubeVariableIdeal D) ∧
    ∀ P ∈ boundaryPoints (Vp := V) (t := tt) D.X2.F Y, ∀ Q, IsMonomialRadiusMove D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) P Q →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) P

def IdealNormLeOnTubeOfLeOnLevelUntiltPoints : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ →
    ∀ J J' : IdealSheaf k D.K₂, IsCoherentIdeal Y J → IsCoherentIdeal Y J' → IsCosupportedIn Y J (boundaryIdeal D) → IsCosupportedIn Y J' (boundaryIdeal D) →
      (∀ P ∈ levelUntiltPoints V tt D Y V'', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y J P ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y J' P) →
      ∀ w ∈ D.X2.F.tube Vs, idealNorm Y J w ≤ idealNorm Y J' w

def ExistsUntiltOverNormSpherePoint : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ →
    ∀ w ∈ D.X2.F.normSphere ∩ D.X2.F.tube Vs, ∃ P ∈ levelUntiltPoints V tt D Y V'', P.LiesOver w

end
end NormSphereUntiltPoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
