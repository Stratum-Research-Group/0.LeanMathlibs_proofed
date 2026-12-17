import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ExtensionFieldTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ZeroRadiusTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer Set
universe u

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {m : ℕ} {t : Fin m → k} {K : Type u} [Field K] [Algebra k K]

theorem mem_space_zero_iff_comapBase_mem (b : BaseGermData k p κ t K) {R' : Subalgebra k (b.T.Kf 0)} :
    R' ∈ (b.T.X' 0).F.X ↔ comapBase (K := K) R' ∈ b.B.F.X := by
  rw [b.T.base_X]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rwa [comapBase_mapToExtensionField]
  · intro h
    exact ⟨_, h, mapToExtensionField_comapBase b.T.base_bij.2 R'⟩

theorem mapToExtensionField_mem_space_zero_iff (b : BaseGermData k p κ t K) {R : Subalgebra k K} :
    mapToExtensionField (K' := b.T.Kf 0) R ∈ (b.T.X' 0).F.X ↔ R ∈ b.B.F.X := by
  rw [mem_space_zero_iff_comapBase_mem, comapBase_mapToExtensionField]

theorem boundaryIdeal_zero_mapToExtensionField [FaithfulSMul k K] (hI : IdealSheafProperties k) (b : BaseGermData k p κ t K) {R : Subalgebra k K} (hR : R ∈ b.B.F.X) :
    (b.T.X' 0).F.π (mapToExtensionField R) = algebraMap K (b.T.Kf 0) '' b.B.F.π R := by
  rw [(b.T.X' 0).piEq _ ((mapToExtensionField_mem_space_zero_iff b).2 hR), pullToExtension_mapToExtensionField, hI.pull_self b.B.F.var b.B.F.idl hR]

theorem idealNorm_boundaryIdeal_zero_eq [FaithfulSMul k K] (hI : IdealSheafProperties k) (b : BaseGermData k p κ t K) (u : LocalSeminorm k (b.T.Kf 0)) :
    idealNorm (b.T.X' 0).F.X (b.T.X' 0).F.π u = idealNorm b.B.F.X b.B.F.π (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u) := by
  rw [b.T.base_X]
  exact idealNorm_image_mapToExtensionField _ _ _ (fun R hR => boundaryIdeal_zero_mapToExtensionField hI b hR) u

theorem exists_isCentredAt_zero_iff (b : BaseGermData k p κ t K) (u : LocalSeminorm k (b.T.Kf 0)) :
    (∃ R' ∈ (b.T.X' 0).F.X, u.IsCentredAt R') ↔ ∃ R ∈ b.B.F.X, (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u).IsCentredAt R := by
  rw [b.T.base_X]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, hc⟩
    exact ⟨R, hR, restrictToSubfield_isCentredAt_iff.2 hc⟩
  · rintro ⟨R, hR, hc⟩
    exact ⟨_, ⟨R, hR, rfl⟩, restrictToSubfield_isCentredAt_iff.1 hc⟩

theorem mem_tube_zero_iff [FaithfulSMul k K] (hI : IdealSheafProperties k) (b : BaseGermData k p κ t K) (u : LocalSeminorm k (b.T.Kf 0)) :
    u ∈ (b.T.X' 0).F.tube (b.T.X' 0).F.X ↔ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u ∈ b.B.F.tube b.B.F.X := by
  unfold EquivariantBoundaryVariety.tube
  simp only [Set.mem_ofPred_eq]
  rw [exists_isCentredAt_zero_iff b u, restrictToSubfield_point, mem_space_zero_iff_comapBase_mem]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [← mapToExtensionField_comapBase b.T.base_bij.2 u.R, boundaryIdeal_zero_mapToExtensionField hI b h1, one_mem_image_algebraMap_iff] at h2
    exact h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [← mapToExtensionField_comapBase b.T.base_bij.2 u.R, boundaryIdeal_zero_mapToExtensionField hI b h1, one_mem_image_algebraMap_iff]
    exact h2

theorem mem_normSphere_zero_iff [FaithfulSMul k K] (hI : IdealSheafProperties k) (b : BaseGermData k p κ t K) (u : LocalSeminorm k (b.T.Kf 0)) :
    u ∈ (b.T.X' 0).F.normSphere ↔ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u ∈ b.B.F.normSphere := by
  unfold EquivariantBoundaryVariety.normSphere
  simp only [Set.mem_ofPred_eq]
  rw [mem_tube_zero_iff hI, idealNorm_boundaryIdeal_zero_eq hI]

theorem exists_isCentredAt_zero_of_mem_normSphere (b : BaseGermData k p κ t K) {u : LocalSeminorm k (b.T.Kf 0)} (hu : u ∈ (b.T.X' 0).F.normSphere) :
    ∃ R ∈ b.B.F.X, u.IsCentredAt (mapToExtensionField R) ∧ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) u).IsCentredAt R := by
  obtain ⟨R, hR, hc⟩ := (exists_isCentredAt_zero_iff b u).1 hu.1.2.2
  exact ⟨R, hR, restrictToSubfield_isCentredAt_iff.1 hc, hc⟩

theorem liftLocalSeminorm_mem_normSphere_zero_iff [FaithfulSMul k K] (hI : IdealSheafProperties k) (b : BaseGermData k p κ t K) (w : LocalSeminorm k K) :
    liftLocalSeminorm b.T.base_bij w ∈ (b.T.X' 0).F.normSphere ↔ w ∈ b.B.F.normSphere := by
  rw [mem_normSphere_zero_iff hI, restrictToSubfield_liftLocalSeminorm]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ZeroRadiusTube
