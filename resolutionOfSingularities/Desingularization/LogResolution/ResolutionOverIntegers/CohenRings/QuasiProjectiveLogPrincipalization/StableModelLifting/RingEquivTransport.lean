import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.MapToExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapToExtensionField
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
  (f : K ≃+* K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : ∀ x, f x ∈ R' ↔ x ∈ R)
include hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mem_iff_symm_mem {y : K'} : y ∈ R' ↔ f.symm y ∈ R := by rw [← hR, f.apply_symm_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.symm_mem_iff_mem : ∀ y, f.symm y ∈ R ↔ y ∈ R' := fun _ => (mem_iff_symm_mem f hR).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isUnitIn_map_iff {x : K} : IsUnitIn R' (f x) ↔ IsUnitIn R x := by
  unfold IsUnitIn; rw [← map_inv₀, hR, hR, map_ne_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.nonUnitsIn_eq_image : nonUnitsIn R' = f '' nonUnitsIn R := by
  ext y; obtain ⟨x, rfl⟩ := f.surjective y; rw [f.injective.mem_set_image]
  show (f x ∈ R' ∧ ¬ IsUnitIn R' (f x)) ↔ (x ∈ R ∧ ¬ IsUnitIn R x)
  rw [hR, isUnitIn_map_iff f hR]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.spanIn_image (S : Set K) : spanIn R' (f '' S) = f '' spanIn R S := by
  ext y; constructor
  · intro hy
    change y ∈ Submodule.span R' (f '' S) at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, Submodule.subset_span hx, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨z, hz, rfl⟩ := hb
      exact ⟨x + z, Submodule.add_mem _ hx hz, map_add _ _ _⟩
    | smul r a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      have hc : f.symm r ∈ R := (mem_iff_symm_mem f hR).1 r.2
      refine ⟨f.symm r * x, ?_, ?_⟩
      · have : (⟨f.symm r, hc⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
        exact this
      · rw [map_mul, f.apply_symm_apply]; rfl
  · rintro ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    change f x ∈ Submodule.span R' (f '' S)
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have := Submodule.smul_mem (Submodule.span R' (f '' S)) (⟨f r, (hR r).2 r.2⟩ : R') ha
      have e : f (r • a) = (⟨f r, (hR r).2 r.2⟩ : R') • f a := by
        change f ((r : K) * a) = f r * f a; rw [map_mul]
      rw [e]; exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.radicalIn_image (I : Set K) : radicalIn R' (f '' I) = f '' radicalIn R I := by
  ext y; obtain ⟨x, rfl⟩ := f.surjective y; rw [f.injective.mem_set_image]
  show (f x ∈ R' ∧ ∃ n : ℕ, f x ^ n ∈ spanIn R' (f '' I)) ↔ (x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ spanIn R I)
  rw [hR, spanIn_image f hR]; simp only [← map_pow, f.injective.mem_set_image]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.radicalIn_singleton_apply (x : K) : radicalIn R' {f x} = f '' radicalIn R {x} := by
  rw [← radicalIn_image f hR, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isPrincipalAt_iff_of_image_eq (J : IdealSheaf k K) (J' : IdealSheaf k K') (hJ : J' R' = f '' J R) : IsPrincipalAt J' R' ↔ IsPrincipalAt J R := by
  unfold IsPrincipalAt; rw [hJ]; constructor
  · rintro ⟨g, hg⟩
    refine ⟨f.symm g, ?_⟩
    rw [← Set.image_injective.2 f.injective |>.eq_iff, ← spanIn_image f hR, Set.image_singleton,
      f.apply_symm_apply]; exact hg
  · rintro ⟨g, hg⟩
    refine ⟨f g, ?_⟩
    rw [hg, ← spanIn_image f hR, Set.image_singleton]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.restrictRingEquiv : R ≃+* R' where
  toFun a := ⟨f (a : K), (hR a).2 a.2⟩
  invFun b := ⟨f.symm b, (mem_iff_symm_mem f hR).1 b.2⟩
  left_inv a := Subtype.ext (f.symm_apply_apply (a : K))
  right_inv b := Subtype.ext (f.apply_symm_apply b)
  map_mul' a b := Subtype.ext (map_mul f (a : K) b)
  map_add' a b := Subtype.ext (map_add f (a : K) b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.coe_restrictRingEquiv_apply (a : R) : ((restrictRingEquiv f hR a : R') : K') = f (a : K) := rfl

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K'))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.ringEquiv : K ≃+* K' := RingEquiv.ofBijective (algebraMap K K') hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.ringEquiv_apply (x : K) : ringEquiv hb x = algebraMap K K' x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.image_ringEquiv (S : Set K) : ringEquiv hb '' S = algebraMap K K' '' S := rfl

include hb in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.ringEquiv_mem_mapToExtensionField_iff (R : Subalgebra k K) : ∀ x, ringEquiv hb x ∈ mapToExtensionField (K' := K') R ↔ x ∈ R := fun _ => algebraMap_mem_mapToExtensionField_iff

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
