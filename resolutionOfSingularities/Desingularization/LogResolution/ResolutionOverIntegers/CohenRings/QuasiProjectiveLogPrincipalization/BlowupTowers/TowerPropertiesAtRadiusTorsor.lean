import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentAtRadiusVariable
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace RadiusTorsorTower

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

def TowerPropertiesAtRadiusTorsor : Prop :=
  FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorFrame T i r₀),
    StablePrincipalization.RadiusTorsorResolutionIsDomain V (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i)) (IsTorsorEquivariant D V t) ∧
    StablePrincipalization.ExistsCommonStableModelOverOpen D.X2.F (torsorOpenMoves D V t) (IsTorsorEquivariant D V t) κ ∧
    RadiusVariableDescent.DescentAtRadiusVariable V (T.X' i).F D.X2.F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) (T.X' i) W W J)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i)) (IsTorsorEquivariant D V t) κ t D.Tt r₀ ∧
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenOfOpen (T.X' i).F D.X2.F (IsTorsorEquivariant D V t) ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenInLogBlowup (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i))
end

end RadiusTorsorTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
