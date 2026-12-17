import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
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
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.union_inv_not_mem_mapToExtensionField (A : Subalgebra k K) (p : Ideal A) :
    ((mapToExtensionField (K' := K') A : Set K') ∪ {x | ∃ b : mapToExtensionField (K' := K') A, b ∉ p.comap (equivMapToExtensionField (K' := K') A).symm ∧
      x = (b : K')⁻¹}) = algebraMap K K' '' ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹}) := by
  rw [Set.image_union, coe_mapToExtensionField]; congr 1
  ext y; constructor
  · rintro ⟨b', hb', rfl⟩
    obtain ⟨b, rfl⟩ := (equivMapToExtensionField (K' := K') A).surjective b'
    rw [Ideal.mem_comap, AlgEquiv.symm_apply_apply] at hb'
    exact ⟨_, ⟨b, hb', rfl⟩, by rw [equivMapToExtensionField_apply, map_inv₀]⟩
  · rintro ⟨x, ⟨b, hb', rfl⟩, rfl⟩
    refine ⟨equivMapToExtensionField (K' := K') A b, ?_, by rw [equivMapToExtensionField_apply, map_inv₀]⟩
    rw [Ideal.mem_comap, AlgEquiv.symm_apply_apply]; exact hb'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.localizationAt_mapToExtensionField (A : Subalgebra k K) (p : Ideal A) :
    localizationAt (mapToExtensionField (K' := K') A) (p.comap (equivMapToExtensionField (K' := K') A).symm) = mapToExtensionField (localizationAt A p) := by
  unfold localizationAt; rw [union_inv_not_mem_mapToExtensionField, adjoin_image_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.spec_mapToExtensionField (A : Subalgebra k K) :
    spec (mapToExtensionField (K' := K') A) = (fun R => mapToExtensionField (K' := K') R) '' spec A := by
  ext R'; constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨localizationAt A (q.comap (equivMapToExtensionField (K' := K') A)), ⟨_, Ideal.comap_isPrime _ _, rfl⟩, ?_⟩
    simp only
    rw [← localizationAt_mapToExtensionField]
    congr 1; ext a; rw [Ideal.mem_comap, Ideal.mem_comap, AlgEquiv.apply_symm_apply]
  · rintro ⟨R, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, Ideal.comap_isPrime _ _, (localizationAt_mapToExtensionField A p).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mapToExtensionField_mem_spec_mapToExtensionField_iff {A R : Subalgebra k K} : mapToExtensionField (K' := K') R ∈ spec (mapToExtensionField (K' := K') A) ↔ R ∈ spec A := by
  rw [spec_mapToExtensionField]; exact mapToExtensionField_injective.mem_set_image

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K'))
include hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.mem_spec_mapToExtensionField_iff {A : Subalgebra k K} {R' : Subalgebra k K'} :
    R' ∈ spec (mapToExtensionField (K' := K') A) ↔ comapBase (K := K) R' ∈ spec A := by
  conv_lhs => rw [← mapToExtensionField_comapBase hb.2 R']
  exact mapToExtensionField_mem_spec_mapToExtensionField_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.forall_iff_forall_algebraMap {P : K' → Prop} : (∀ y, P y) ↔ ∀ x : K, P (algebraMap K K' x) :=
  ⟨fun h x => h _, fun h y => by rw [← ExtensionFieldTransfer.algebraMap_invAlgebraMap hb y]; exact h _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.exists_iff_exists_algebraMap {P : K' → Prop} : (∃ y, P y) ↔ ∃ x : K, P (algebraMap K K' x) :=
  ⟨fun ⟨y, h⟩ => ⟨invAlgebraMap hb y, by rwa [ExtensionFieldTransfer.algebraMap_invAlgebraMap]⟩, fun ⟨x, h⟩ => ⟨_, h⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.algEquiv : K ≃ₐ[k] K' := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k K K') hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.fg_mapToExtensionField_iff {A : Subalgebra k K} : (mapToExtensionField (K' := K') A).FG ↔ A.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have e : (mapToExtensionField (K' := K') A).map (algEquiv hb).symm.toAlgHom = A := by
    ext x; rw [Subalgebra.mem_map]; constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := mem_mapToExtensionField.1 hy
      change (algEquiv hb).symm (algebraMap K K' z) ∈ A
      rwa [show (algEquiv hb).symm (algebraMap K K' z) = z from (algEquiv hb).symm_apply_apply z]
    · intro hx
      exact ⟨_, algebraMap_mem_mapToExtensionField_iff.2 hx, (algEquiv hb).symm_apply_apply x⟩
  rw [← e]; exact h.map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport.isNormalAffineChart_mapToExtensionField_iff {A : Subalgebra k K} : ToricExtension.IsNormalAffineChart (mapToExtensionField (K' := K') A) ↔ ToricExtension.IsNormalAffineChart A := by
  unfold ToricExtension.IsNormalAffineChart; rw [fg_mapToExtensionField_iff hb]; apply and_congr Iff.rfl; apply and_congr
  · rw [forall_iff_forall_algebraMap hb]; apply forall_congr'; intro x
    rw [exists_iff_exists_algebraMap hb]; apply exists_congr; intro a; rw [algebraMap_mem_mapToExtensionField_iff, exists_iff_exists_algebraMap hb]
    apply and_congr Iff.rfl; apply exists_congr; intro b
    rw [algebraMap_mem_mapToExtensionField_iff, (algebraMap K K').injective.ne_iff' (map_zero _), ← map_div₀,
      (algebraMap K K').injective.eq_iff]
  · rw [forall_iff_forall_algebraMap hb]; apply forall_congr'; intro x
    rw [isIntegral_mapToExtensionField_iff hb, algebraMap_mem_mapToExtensionField_iff]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.ExtensionFieldTransport
