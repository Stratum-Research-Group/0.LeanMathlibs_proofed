import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.IdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace ExtensionFieldLocalization
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R0 R : Subalgebra k K} (h : R0 ≤ R) (S : Set K) :
    spanIn R (spanIn R0 S) = spanIn R S :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le h))
    (fun _ hx => Submodule.span_mono subset_spanIn hx)

end ExtensionFieldLocalization

namespace ExtensionFieldLocalization
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {m : ℕ} {t : Fin m → k} {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem faithfulSMul_field (b : BaseGermData k p κ t K) : FaithfulSMul k (b.T.Kf 0) :=
  (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
    exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective k K))

theorem isLocalSubalgebra_of_mem_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := exists_isNormalAffineChart_of_mem hW hR
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hA).1

theorem pullback_mapToExtensionField_eq_image (hI : IdealSheafProperties k) (F : EquivariantBoundaryVariety k K 0) (b : BaseGermData k p κ t K) (I : IdealSheaf k K) (hBI : IsBaseIn F b I) (J : IdealSheaf k K)
    (J0 : IdealSheaf k (b.T.Kf 0)) (hJ : ∀ R0 ∈ b.B.F.X, J0 (mapToExtensionField R0) = algebraMap K (b.T.Kf 0) '' pullback F.X J R0)
    {R R0 : Subalgebra k K} (hloc : IsLocalSubalgebra R) (hR0 : R0 ∈ b.B.F.X) (hd : Dominates R R0) :
    pullback (b.T.X' 0).F.X J0 (mapToExtensionField R) = algebraMap K (b.T.Kf 0) '' pullback F.X J R := by
  have := faithfulSMul_field b
  obtain ⟨Rx, hRx, -, -, -, -, -, -, hd0⟩ := hBI.2.1.1 hR0
  have hl0 := isLocalSubalgebra_of_mem_isNormalVariety b.B.F.var hR0
  rw [hI.pull_at (b.T.X' 0).F.var ((ZeroRadiusTube.mapToExtensionField_mem_space_zero_iff b).2 hR0) ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isLocalSubalgebra_mapToExtensionField_iff b.T.base_bij).2 hloc)
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.dominates_mapToExtensionField_iff.2 hd), hJ R0 hR0, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image, hI.pull_at F.var hRx hl0 hd0,
    spanIn_spanIn_of_le hd.1, hI.pull_at F.var hRx hloc (dominates_trans hd hd0)]

end ExtensionFieldLocalization

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem monomialBoundednessLocalOverBase_of_normalizationFinite (hNF : NormalizationFinite k) : MonomialBoundednessLocalOverBase k p κ red s t φ := by
  intro hB K _ _ _ F h hP hM hFX b I hBI c cB a u w ha hw hCA
  classical
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  have := ExtensionFieldLocalization.faithfulSMul_field b
  have hb := b.T.base_bij
  obtain ⟨R, hRc, hcR, hRB, hcuR⟩ := hCA
  have hRB2 := hRB
  obtain ⟨R0', hR0', -, -, -, -, -, -, hdR⟩ := hRB2
  obtain ⟨R0, hR0, rfl⟩ : ∃ R0 ∈ b.B.F.X, mapToExtensionField (K' := b.T.Kf 0) R0 = R0' := by
    rw [b.T.base_X] at hR0'; exact hR0'
  have hd : Dominates R R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.dominates_mapToExtensionField_iff.1 hdR
  have hvc : IsNormalVariety (normalizedBlowup F.X c.1) :=
    ((modelProperties_of_frobeniusLiftBase hNF hB).var (⟨c.1, c.2, rfl⟩ : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X c.1))).1
  have hloc : IsLocalSubalgebra R := ExtensionFieldLocalization.isLocalSubalgebra_of_mem_isNormalVariety hvc hRc
  have hπ : pullback (b.T.X' 0).F.X (b.T.X' 0).F.π (mapToExtensionField R) = algebraMap K (b.T.Kf 0) '' pullback F.X F.π R :=
    ExtensionFieldLocalization.pullback_mapToExtensionField_eq_image (idealSheafProperties_of_frobeniusLiftBase hB) F.toEquivariantBoundaryVariety b I hBI F.π _
      (fun R1 hR1 => by rw [ZeroRadiusTube.boundaryIdeal_zero_mapToExtensionField (idealSheafProperties_of_frobeniusLiftBase hB) b hR1, hBI.2.2 R1 hR1]) hloc hR0 hd
  have ha' : pullback (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X a) (mapToExtensionField R) =
      algebraMap K (b.T.Kf 0) '' pullback F.X a R :=
    ExtensionFieldLocalization.pullback_mapToExtensionField_eq_image (idealSheafProperties_of_frobeniusLiftBase hB) F.toEquivariantBoundaryVariety b I hBI a _
      (fun R1 _ => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.pullToExtension_mapToExtensionField F.X a R1) hloc hR0 hd
  have hgood : IsLogRegular (pullback (b.T.X' 0).F.X (b.T.X' 0).F.π) (mapToExtensionField R) ↔ IsLogRegular (pullback F.X F.π) R :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isLogRegular_map_iff (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.ringEquivOfBijective hb) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.ringEquivOfBijective_mem_mapToExtensionField_iff hb R) _ _ hπ
  have hmono : boundaryMonoid (pullback (b.T.X' 0).F.X (b.T.X' 0).F.π) (mapToExtensionField R) =
      algebraMap K (b.T.Kf 0) '' boundaryMonoid (pullback F.X F.π) R :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.boundaryMonoid_eq_image (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.ringEquivOfBijective hb) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.ringEquivOfBijective_mem_mapToExtensionField_iff hb R) _ _ hπ
  have hnorm : idealNorm (b.T.X' 0).F.X (pullToExtension (K' := b.T.Kf 0) F.X a) u.1 = idealNorm F.X a w.1 := by
    rw [hw]; exact baseIdealNormEqIdealNorm_of_normalizationFinite hNF hB K F h hP hM hFX b I hBI a ha u
  have hcw : w.1 = restrictToSubfield (K := K) u.1 := hw
  have hcR' : w.1.IsCentredAt R := by rw [hcw]; exact hcR
  constructor
  · rintro ⟨R1, hR1, hc1, T, hTm, hTs, hTv⟩
    obtain rfl : R1 = R := (valuativePointProperties_of_frobeniusLiftBase hB).cen_uniq hvc hR1.1 hRc hc1 hcR'
    refine ⟨mapToExtensionField R1, ⟨hRB, hgood.2 hR1.2⟩, hcuR, T.image (algebraMap K (b.T.Kf 0)), ?_, ?_, ?_⟩
    · rw [Finset.coe_image, hmono]; exact Set.image_mono hTm
    · rw [ha', Finset.coe_image, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image]; exact Set.image_mono hTs
    · intro m hm
      obtain ⟨m0, hm0, rfl⟩ := Finset.mem_image.1 hm
      have h1 := hTv m0 hm0
      rw [hnorm]; rw [hcw, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_apply] at h1; rw [hcw]; exact h1
  · rintro ⟨R', hR', hc', T', hTm, hTs, hTv⟩
    obtain rfl : R' = mapToExtensionField R := ExtensionFieldTransport.eq_of_isCentredAt_of_mem_normalizedBlowup (b.T.X' 0).F.var cB hR'.1 hRB hc' hcuR
    have hT' : algebraMap K (b.T.Kf 0) '' ↑(T'.image (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.invAlgebraMap hb)) = (↑T' : Set (b.T.Kf 0)) := by
      rw [Finset.coe_image, Set.image_image]; simp only [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_invAlgebraMap, Set.image_id']
    refine ⟨R, ⟨hRc, hgood.1 hR'.2⟩, hcR', T'.image (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.invAlgebraMap hb), ?_, ?_, ?_⟩
    · intro m hm
      rw [Finset.coe_image] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      have h1 := hTm hm'
      rw [hmono] at h1
      obtain ⟨m0, hm0, rfl⟩ := h1
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.invAlgebraMap_algebraMap]; exact hm0
    · apply (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.image_algebraMap_subset_iff (K' := b.T.Kf 0)).1
      rw [← ha', ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.spanIn_mapToExtensionField_image, hT']; exact hTs
    · intro m hm
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
      have h1 := hTv m' hm'
      rw [hnorm, hcw] at h1
      rw [hcw, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_apply, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.algebraMap_invAlgebraMap]; exact h1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
