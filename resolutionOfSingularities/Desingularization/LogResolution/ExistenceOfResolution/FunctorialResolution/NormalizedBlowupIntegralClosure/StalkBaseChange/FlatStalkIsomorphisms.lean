import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.FlatStalkIsomorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsPreimmersion g] (x : X) :
    IsIso (g.stalkMap x) := by
  have hflat : (g.stalkMap x).hom.Flat := Flat.stalkMap g x
  have hsurj := g.stalkMap_surjective x
  let _ := (g.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hflat
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj := FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have := hU.isOpenImmersion_fromSpec
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.isIso_stalkMap_pullback_fst_fromSpecStalk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.FromSpecStalkBaseChangeStalkIso.{u} := fun _ _ f x z =>
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst f (Scheme.fromSpecStalk _ x)) z

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.FlatStalkIsomorphisms
