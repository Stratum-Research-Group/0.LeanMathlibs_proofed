import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.StalkIsomorphism
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {Y Y' : Scheme.{u}} (ν : Y' ⟶ Y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.exists_isIso_stalkMap_of_mem (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν) (W : Y.Opens) (hW : (W : Set Y).Nonempty) :
    ∃ z : Y', ν.base z ∈ W ∧ IsIso (ν.stalkMap z) := by
  obtain ⟨V, hVd, -, hiso⟩ := hB
  obtain ⟨y, hyW, hyV⟩ := hVd.inter_open_nonempty (W : Set Y) W.isOpen hW
  let z0 : (ν ⁻¹ᵁ V : Y'.Opens) := (asIso (ν ∣_ V)).inv.base ⟨y, hyV⟩
  have hz0 : (ν ∣_ V).base z0 = ⟨y, hyV⟩ := by
    exact Scheme.inv_hom_apply (asIso (ν ∣_ V)) _
  have hy : ν.base z0.1 = y := by
    rw [← morphismRestrict_base_coe, hz0]
  refine ⟨z0.1, hy ▸ hyW, ?_⟩
  have : IsIso ((ν ∣_ V).stalkMap z0) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictStalkMap ν V z0)).1 this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.surjective_presheaf_map_eqToHom (X : Scheme.{u}) {A B : X.Opens} (h : A = B) :
    Function.Surjective (X.presheaf.map (eqToHom h).op) := by
  subst h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact fun y => ⟨y, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.StalkIsomorphism
