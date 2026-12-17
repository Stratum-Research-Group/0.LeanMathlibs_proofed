import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SmallDefectInputs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem cubeTower_bound {k K : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hD : FrobeniusLiftBase k p κ red s t φ)
    (hFN : FiniteNormalization k) [Field K] [Algebra k K] [FaithfulSMul k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (hsc : BoundaryContainsParameters B.F t)
    (T : CubeTower B.F) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.DimAddPDegreeBounded (p := p) T := by
  have f0 : FaithfulSMul k (T.Kf 0) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hov := OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD) hsc (T.X' 0)
  have hmod := ((FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hD hFN).self (T.X' 0).F).1
  exact ⟨_, fun R hR h1 => ⟨_, le_rfl, dimAddPDegreeEq_of_mem_boundary hD hFN _ hov _ hmod R hR h1⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
