import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.ZeroNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.NormSphereBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem normSphereOverBase_of_normalizationFinite (hNF : NormalizationFinite Λ) : BaseSphereInclusionMemNormSphere Λ p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI u
  have hBL : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u.1 ∈ b.B.F.normSphere := (ZeroRadiusTube.mem_normSphere_zero_iff (idealSheafProperties_of_frobeniusLiftBase hB) b u.1).1 u.2
  have hW : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  have hne : b.B.F.X.Nonempty := ⟨_, hBL.1.1⟩
  obtain ⟨F'', hX, hπ, -, -⟩ := frameOfOpenTrivialGrading_of_modelProperties (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) K 0 F.toEquivariantBoundaryVariety
    (normalizedBlowup F.X I) b.B.F.X hW hBI.2.1 hne
  have hpts := frameOfOpenTubeEq_of_valuativePointProperties (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) K 0 0 F.toEquivariantBoundaryVariety F''
    (normalizedBlowup F.X I) b.B.F.X hW hBI.2.1 hX hπ
  have hL : b.B.F.normSphere = F''.normSphere :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.normSphere_congr b.B.F F'' hX.symm (fun R hR => by rw [hBI.2.2 R hR, hπ])
  rw [hL, hpts.2] at hBL
  exact hBL.1

theorem baseIdealNormEqIdealNorm_of_normalizationFinite (hNF : NormalizationFinite Λ) : BaseIdealNormEqIdealNorm Λ p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI a ha u
  have hW : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨hWv, -, hMod, -⟩ := (modelProperties_of_frobeniusLiftBase hNF hB).var hW
  obtain ⟨R, hR, -, hc⟩ := ZeroRadiusTube.exists_isCentredAt_zero_of_mem_normSphere b u.2
  rw [b.T.base_X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.idealNorm_pullToExtension]
  change idealNorm b.B.F.X (pullback F.X a) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u.1) = idealNorm F.X a (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u.1)
  rw [(valuativePointProperties_of_frobeniusLiftBase hB).norm_res hWv hBI.2.1.1 ⟨R, hR, hc⟩]
  exact (valuativePointProperties_of_frobeniusLiftBase hB).norm_pull F.var hWv hMod.1 ha.1 ⟨R, hBI.2.1.1 hR, hc⟩

theorem blowupAgreesWithBaseAtCenter_of_normalizationFinite (hNF : NormalizationFinite Λ) : NormalizedBlowupCenterAgreesWithBase Λ p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI u
  obtain ⟨R, hR, hcu, hc⟩ := ZeroRadiusTube.exists_isCentredAt_zero_of_mem_normSphere b u.2
  have : FaithfulSMul Λ (b.T.Kf 0) := (faithfulSMul_iff_algebraMap_injective Λ _).2 (by
    rw [IsScalarTower.algebraMap_eq Λ K (b.T.Kf 0)]
    exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective Λ K))
  have hR0 : mapToExtensionField (K' := b.T.Kf 0) R ∈ (b.T.X' 0).F.X := (ZeroRadiusTube.mapToExtensionField_mem_space_zero_iff b).2 hR
  have hone : IsCoherentIdeal (b.T.X' 0).F.X unitIdeal :=
    ((idealSheafProperties_of_frobeniusLiftBase hB).ops (b.T.X' 0).F.idl (b.T.X' 0).F.idl).2.2.2.2
  refine ⟨R, hBI.2.1.1 hR, hc, ?_, hcu⟩
  rw [(normalizedBlowupProperties_of_frobeniusLiftBase hNF hB).of_princ (b.T.X' 0).F.var hone hR0]
  exact ⟨1, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.spanIn_one _).symm⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
