import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.MonomialRadiusMove
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TorsorMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.IdealNormFromMonomialSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SpanSubmodule
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GeneratorIdealStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UntiltsOverNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
universe u

namespace CenteredRestriction

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

theorem cubeVariableAndBoundaryNormsConstant_of_frobeniusLiftBase [FaithfulSMul k K] [Fact (BoundaryContainsParameters B.F tt)] (hB : FrobeniusLiftBase k p κ red s tt φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.NormSphereUntiltPoints.CubeVariableAndBoundaryNormsConstantAlongMoves κ V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  intro hG hAx r₀ s₁ Vt D Vc Y sY oY
  have : FaithfulSMul k D.K₂ := (faithfulSMul_iff_algebraMap_injective k D.K₂).2 (by
    rw [IsScalarTower.algebraMap_eq k K D.K₂]
    exact (algebraMap K D.K₂).injective.comp (FaithfulSMul.algebraMap_injective k K))
  have hCy : UntiltFieldIsValued V := hG.2.2.1
  obtain ⟨-, -, -, hYD, hWH, -, -, -, hA, hBp, -⟩ := oY
  have hYD' := hYD
  obtain ⟨⟨W, hW, hYW⟩, hYne, -⟩ := hYD'
  have hmv := (ToricExtension.modelProperties k).var hW
  have hYv : IsNormalVariety Y := ToricExtension.openSubsetIsVariety k D.K₂ Y W hmv.1 hYW hYne
  have hYo : ∀ R ∈ Y, ∃ R₀ ∈ D.X2.F.X, Dominates R R₀ := fun R hR => hmv.2.2.1.1 R (hYW.1 hR)
  obtain ⟨hlI, hlInv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.lambdaIdeal_isCoherent_and_invariant D hYo
  have hπY : IsCoherentIdeal Y (boundaryIdeal D) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.isCoherentIdeal_mono hYW.1 hmv.2.2.2.1.1
  refine ⟨hlI, hlInv, fun P hP Q hQ => ?_⟩
  obtain ⟨R, hR, hcP, hcQ, hmo⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.CenteredRestriction.exists_isCenter_seminorm_eq_of_isMonomialRadiusMove V D hB
    (OrderReductionOnBalls.monomialEqProdChartCoordMulUnit k p κ red s tt φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime k)) hG.1 hYD hWH hP hQ
  obtain ⟨mT, hmT, hTR⟩ := hWH.2.2.2.2.2.1.2.2 R hR
  have hπR : boundaryIdeal D R = spanIn R {mT ^ r₀} := hWH.2.2.2.2.2.2.1 R hR mT hTR
  have hmem : mT ^ r₀ ∈ R := pow_mem hmT.1 r₀
  have hπP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) P = P.seminorm (mT ^ r₀) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.untiltPointHasSeminorm (Λ := k) (t := tt)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k) hCy hYv P hR hcP hmem hπR
  have hπQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) Q = Q.seminorm (mT ^ r₀) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.untiltPointHasSeminorm (Λ := k) (t := tt)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k) hCy hYv Q hR hcQ hmem hπR
  have hπeq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) P := by
    rw [hπP, hπQ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_pow Q (hcQ.1 hmT.1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_pow P (hcP.1 hmT.1), hmo mT hmT]
  refine ⟨?_, hπeq⟩
  have hlamR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.lambdaIdeal_eq_spanIn_torsorMu D (hYo R hR)
  have hμR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.cubeVariableImage D ∈ R := by
    obtain ⟨R₀, hR₀, hd⟩ := hYo R hR
    exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.torsorMu_mem_of_mem_space D hR₀)
  have hlamP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) P = P.seminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.cubeVariableImage D) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.untiltPointHasSeminorm (Λ := k) (t := tt)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k) hCy hYv P hR hcP hμR hlamR
  have hlamQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) Q = Q.seminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.cubeVariableImage D) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_eq_seminorm_of_eq_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.untiltPointHasSeminorm (Λ := k) (t := tt)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k) hCy hYv Q hR hcQ hμR hlamR
  have hl16 := ((ToricExtension.idealSheafProperties k).ops hlI hlI).2.2.1 16
  have hl32 := ((ToricExtension.idealSheafProperties k).ops hlI hlI).2.2.1 32
  have hp4 := ((ToricExtension.idealSheafProperties k).ops hπY hπY).2.2.1 4
  have hp16 := ((ToricExtension.idealSheafProperties k).ops hπY hπY).2.2.1 16
  have opsA : ∀ X : UntiltPoint V k D.K₂ tt, IsCenter X R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiNumerator D) X = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) X ^ 16 * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) X ^ 4 ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiDenominator D) X = max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (cubeVariableIdeal D) X ^ 32) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (boundaryIdeal D) X ^ 16) := by
    intro X hX
    have c : ∃ R' ∈ Y, IsCenter X R' := ⟨R, hR, hX⟩
    refine ⟨?_, ?_⟩
    · show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (idealMul (idealPow (cubeVariableIdeal D) 16) (idealPow (boundaryIdeal D) 4)) X = _
      rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hl16 hp4 c).1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hlI hlI c).2.2 16,
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hπY hπY c).2.2 4]
    · show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (idealAdd (idealPow (cubeVariableIdeal D) 32) (idealPow (boundaryIdeal D) 16)) X = _
      rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hl32 hp16 c).2.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hlI hlI c).2.2 32,
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.NormalizedBlowupIdealSum.untiltIdealNorm_idealMul_idealAdd_idealPow hYv hπY hπY c).2.2 16]
  have hAeq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.untiltIdealNorm_eq_of_monomial_seminorm_eq V hCy hYv hR (hA.2.2 R hR) hcP hcQ hmo
  have hBeq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.untiltIdealNorm_eq_of_monomial_seminorm_eq V hCy hYv hR (hBp.2.2 R hR) hcP hcQ hmo
  rw [(opsA Q hcQ).1, (opsA P hcP).1, hπeq] at hAeq
  rw [(opsA Q hcQ).2, (opsA P hcP).2, hπeq] at hBeq
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LambdaIdeal.eq_of_pow_sixteen_mul_eq_of_max_eq ?_ ?_ hAeq hBeq
  · rw [hlamP]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_nonneg P
  · rw [hlamQ]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_nonneg Q

end
end CenteredRestriction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
