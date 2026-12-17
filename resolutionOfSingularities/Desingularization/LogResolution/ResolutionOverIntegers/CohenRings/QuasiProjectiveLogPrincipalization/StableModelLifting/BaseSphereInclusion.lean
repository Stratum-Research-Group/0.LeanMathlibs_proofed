import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem tubeNormSphereSubsetRangeBaseInclusion_of_normalizationFinite (hNF : NormalizationFinite Λ) : TubeNormSphereSubsetRangeBaseInclusion Λ p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI w hwL hwT
  have hW : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨R, hR, -⟩ := hwT.2.2
  have hne : b.B.F.X.Nonempty := ⟨R, hR⟩
  obtain ⟨F'', hX, hπ, -, -⟩ := frameOfOpenTrivialGrading_of_modelProperties (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) K 0 F.toEquivariantBoundaryVariety
    (normalizedBlowup F.X I) b.B.F.X hW hBI.2.1 hne
  have hpts := frameOfOpenTubeEq_of_valuativePointProperties (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) K 0 0 F.toEquivariantBoundaryVariety F''
    (normalizedBlowup F.X I) b.B.F.X hW hBI.2.1 hX hπ
  have hL : b.B.F.normSphere = F''.normSphere :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.NormSphereCongruence.normSphere_congr b.B.F F'' hX.symm (fun R hR => by rw [hBI.2.2 R hR, hπ])
  have hwB : w ∈ b.B.F.normSphere := by
    rw [hL, hpts.2]
    exact ⟨hwL, hwT⟩
  exact ⟨⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.liftLocalSeminorm b.T.base_bij w, (ZeroRadiusTube.liftLocalSeminorm_mem_normSphere_zero_iff (idealSheafProperties_of_frobeniusLiftBase hB) b w).2 hwB⟩,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_liftLocalSeminorm b.T.base_bij w⟩

end

namespace MappedIdealSheafPullback
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {m : ℕ} {t : Fin m → k} {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCoherentIdeal_and_isCosupportedIn_mapIdealSheaf_pullback (hI : IdealSheafProperties k) (hMd : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (b : BaseGermData k p κ t K) (I : IdealSheaf k K)
    (hBI : IsBaseIn F b I) (J : IdealSheaf k K) (hJ : IsCoherentIdeal F.X J ∧ IsCosupportedIn F.X J F.π) :
    IsCoherentIdeal (b.T.X' 0).F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (K' := b.T.Kf 0) (pullback F.X J)) ∧
      IsCosupportedIn (b.T.X' 0).F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (K' := b.T.Kf 0) (pullback F.X J)) (b.T.X' 0).F.π := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨-, -, hMod, -⟩ := hMd.var hW
  have hOv : LiesOver b.B.F.X F.X := fun R hR => hMod.1 R (hBI.2.1.1 hR)
  have hP := hI.pull_idl F.var (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self b.B.F.var) hOv hJ.1
  have hcos : IsCosupportedIn b.B.F.X (pullback F.X J) b.B.F.π := fun R hR => by
    rw [hBI.2.2 R hR]
    exact hP.2.1 F.π hJ.2 R hR
  rw [b.T.base_X]
  refine ⟨(Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isCoherentIdeal_mapIdealSheaf_iff b.T.base_bij).2 hP.1, ?_⟩
  intro R' hR'
  obtain ⟨R, hR, rfl⟩ := hR'
  have h := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isCosupportedIn_mapIdealSheaf_iff b.T.base_bij (W := b.B.F.X) (J := pullback F.X J) (π := b.B.F.π)).2 hcos
    (mapToExtensionField R) ⟨R, hR, rfl⟩
  change (b.T.X' 0).F.π (mapToExtensionField R) ⊆ radicalIn (mapToExtensionField R) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (pullback F.X J) (mapToExtensionField R))
  rw [ZeroRadiusTube.boundaryIdeal_zero_mapToExtensionField hI b hR]
  simp only [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf_apply_mapToExtensionField] at h ⊢
  exact h

theorem idealNorm_restrictToSubfield (hPt : ValuativePointProperties k) (hMd : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) (b : BaseGermData k p κ t K) (I : IdealSheaf k K)
    (hBI : IsBaseIn F b I) (J : IdealSheaf k K) (hJ : IsCoherentIdeal F.X J) (u : CubeNormSphere b.T 0) :
    idealNorm F.X J (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u.1) =
      idealNorm (b.T.X' 0).F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (K' := b.T.Kf 0) (pullback F.X J)) u.1 := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨hWv, -, hMod, -⟩ := hMd.var hW
  obtain ⟨R, hR, -, hc⟩ := ZeroRadiusTube.exists_isCentredAt_zero_of_mem_normSphere b u.2
  rw [b.T.base_X, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.idealNorm_image_mapToExtensionField b.B.F.X (pullback F.X J) _
    (fun R _ => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf_apply_mapToExtensionField _ R) u.1, hPt.norm_res hWv hBI.2.1.1 ⟨R, hR, hc⟩]
  exact (hPt.norm_pull F.var hWv hMod.1 hJ ⟨R, hBI.2.1.1 hR, hc⟩).symm

end MappedIdealSheafPullback

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem baseSphereInclusionContinuous_of_normalizationFinite (hNF : NormalizationFinite Λ) : BaseSphereInclusionContinuous Λ p κ red s t φ := by
  intro hB K _ _ _ F _ _ _ _ b I hBI
  rw [continuous_iInf_rng]
  rintro ⟨J, hJ⟩
  rw [continuous_induced_rng]
  have he : (idealNorm F.X J ∘ baseSphereInclusion b) =
      (fun u : CubeNormSphere b.T 0 => idealNorm (b.T.X' 0).F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (K' := b.T.Kf 0) (pullback F.X J)) u.1) :=
    funext fun u => MappedIdealSheafPullback.idealNorm_restrictToSubfield (valuativePointProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) F.toEquivariantBoundaryVariety b I hBI J hJ.1 u
  rw [he]
  have hg := MappedIdealSheafPullback.isCoherentIdeal_and_isCosupportedIn_mapIdealSheaf_pullback (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) F.toEquivariantBoundaryVariety b I hBI J hJ
  have h1 : @Continuous _ _ (b.T.X' 0).F.topology _
      (idealNorm (b.T.X' 0).F.X (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (K' := b.T.Kf 0) (pullback F.X J))) :=
    continuous_iInf_dom (i := ⟨_, hg⟩) continuous_induced_dom
  exact @Continuous.comp _ _ _ (CubeNormSphere.topology b.T 0) (b.T.X' 0).F.topology _ _ _ h1 continuous_induced_dom

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
