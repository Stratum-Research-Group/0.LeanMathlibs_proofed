import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.RingEquivTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ZeroRadiusTube end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ZeroRadiusTube

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer  Set
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (f : K ≃+* K')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.coe_prod_zpow_map_units {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    ((∏ i, (Units.map f.toMonoidHom (e i)) ^ a i : K'ˣ) : K') = f ((∏ i, e i ^ a i : Kˣ) : K) := by
  have h : (∏ i, (Units.map f.toMonoidHom (e i)) ^ a i) =
      Units.map f.toMonoidHom (∏ i, e i ^ a i) := by
    rw [map_prod]
    simp only [map_zpow]
  rw [h, Units.coe_map]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.symm_image_image (S : Set K) : f.symm '' (f '' S) = S := by
  rw [Set.image_image]
  simp

variable {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : ∀ x, f x ∈ R' ↔ x ∈ R)
include hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.nonUnitMonomialIdeal_map_units {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) :
    nonUnitMonomialIdeal R' (fun i => Units.map f.toMonoidHom (e i)) Q =
      (nonUnitMonomialIdeal R e Q).map (restrictRingEquiv f hR : R →+* R') := by
  unfold nonUnitMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext x'
  obtain ⟨x, rfl⟩ := (restrictRingEquiv f hR).surjective x'
  rw [Set.mem_image]
  constructor
  · rintro ⟨a, ha, ha0, hx⟩
    refine ⟨x, ⟨a, ha, ha0, ?_⟩, rfl⟩
    rw [coe_restrictRingEquiv_apply, coe_prod_zpow_map_units] at hx
    exact f.injective hx
  · rintro ⟨z, ⟨a, ha, ha0, hz⟩, hzx⟩
    have hzx' := (restrictRingEquiv f hR).injective hzx
    subst hzx'
    refine ⟨a, ha, ha0, ?_⟩
    rw [coe_restrictRingEquiv_apply, coe_prod_zpow_map_units, hz]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mapLogCoordinates {πR : Set K} {πR' : Set K'} (hπ : πR' = f '' πR) (C : LogCoordinates R πR) :
    LogCoordinates R' πR' where
  r := C.r
  c := C.c
  e i := Units.map f.toMonoidHom (C.e i)
  Q := C.Q
  y i := f (C.y i)
  fg := C.fg
  sat := C.sat
  gen := C.gen
  mem a ha := by rw [coe_prod_zpow_map_units, hR]; exact C.mem a ha
  yR i := (hR _).2 (C.yR i)
  maxl := by
    rw [nonUnitsIn_eq_image f hR, C.maxl, ← spanIn_image f hR, Set.image_union]
    congr 2
    · ext y; constructor
      · rintro ⟨x, ⟨a, ha, ha0, rfl⟩, rfl⟩; exact ⟨a, ha, ha0, (coe_prod_zpow_map_units f C.e a).symm⟩
      · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨_, ⟨a, ha, ha0, rfl⟩, (coe_prod_zpow_map_units f C.e a).symm⟩
    · rw [← Set.range_comp]; rfl
  dimq := by
    rw [← C.dimq]
    exact (ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv _ _ (restrictRingEquiv f hR) (nonUnitMonomialIdeal_map_units f hR C.e C.Q))).symm
  dim := by rw [← C.dim]; exact (ringKrullDim_eq_of_ringEquiv (restrictRingEquiv f hR)).symm
  mono m hm hm0 hsub := by
    obtain ⟨x, rfl⟩ := f.surjective m
    rw [hR] at hm; rw [map_ne_zero] at hm0
    rw [hπ, radicalIn_singleton_apply f hR, Set.image_subset_image_iff f.injective] at hsub
    obtain ⟨a, ha, u, hu, hx⟩ := C.mono x hm hm0 hsub
    exact ⟨a, ha, f u, (isUnitIn_map_iff f hR).2 hu, by rw [coe_prod_zpow_map_units, hx, map_mul]⟩
  inj a ha b hb u hu h := by
    obtain ⟨u, rfl⟩ := f.surjective u
    rw [coe_prod_zpow_map_units, coe_prod_zpow_map_units, ← map_mul, f.injective.eq_iff] at h
    exact C.inj a ha b hb u ((isUnitIn_map_iff f hR).1 hu) h
  bdry := by
    obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry
    refine ⟨a₀, ha₀, h1, ?_⟩
    rw [hπ, radicalIn_image f hR, coe_prod_zpow_map_units, radicalIn_singleton_apply f hR, h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mapLogCoordinates_monoid {πR : Set K} {πR' : Set K'} (hπ : πR' = f '' πR) (C : LogCoordinates R πR) :
    (mapLogCoordinates f hR hπ C).Q = C.Q := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isSncAt_iff_of_image_eq (π : IdealSheaf k K) (π' : IdealSheaf k K') (hπ : π' R' = f '' π R) : IsSncAt π' R' ↔ IsSncAt π R := by
  constructor
  · rintro ⟨C', hC'⟩
    exact ⟨mapLogCoordinates f.symm (symm_mem_iff_mem f hR) (by rw [hπ, symm_image_image]) C', hC'⟩
  · rintro ⟨C, hC⟩
    exact ⟨mapLogCoordinates f hR hπ C, hC⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isStrictNormalCrossingsPrincipal_iff_of_image_eq (π : IdealSheaf k K) (π' : IdealSheaf k K') (hπ : π' R' = f '' π R) : IsStrictNormalCrossingsPrincipal π' R' ↔ IsStrictNormalCrossingsPrincipal π R := by
  unfold IsStrictNormalCrossingsPrincipal
  rw [isSncAt_iff_of_image_eq f hR π π' hπ]
  exact and_congr Iff.rfl (isPrincipalAt_iff_of_image_eq f hR π π' hπ)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
