import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefsSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModelSupplement
open AlgebraicGeometry CategoryTheory
section
universe u

section
variable {k : Type u} [CommRing k] {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.baseToFunctionField_injective [IsDomain k] [Flat s] : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.baseToFunctionField s) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  let g : k →+* Γ(X, U) := (s.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hg : g.Flat := by
    have h1 : (s.appLE ⊤ U le_top).hom.Flat :=
      HasRingHomProperty.appLE @Flat s inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.Flat :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
    exact RingHom.Flat.comp h2 h1
  have hnt : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  have hgi : Function.Injective g := by
    let := g.toAlgebra
    have : Module.Flat k Γ(X, U) := hg
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U))
      (mem_nonZeroDivisors_of_ne_zero hne)
    have : c • (1 : Γ(X, U)) = c • 0 := by
      rw [Algebra.smul_def, smul_zero, mul_one]; exact hc
    exact one_ne_zero (hreg this)
  have hgerm := germ_injective_of_isIntegral X (genericPoint X) hxU
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.baseToFunctionField s = (X.presheaf.germ U (genericPoint X) hxU).hom.comp g := by
    have key : s.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial =
        s.appLE ⊤ U le_top ≫ X.presheaf.germ U (genericPoint X) hxU := by
      unfold Scheme.Hom.appLE
      rw [Category.assoc, TopCat.Presheaf.germ_res]; rfl
    ext c
    change (s.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom _ = _
    rw [key]; rfl
  rw [this]
  exact hgerm.comp hgi
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.modelOfFlatSeparatedFiniteType (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ModelOfFlatSeparatedFiniteType.{u} p := by
  intro X _ f hft hqc hsep hfl
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_localizedIntegers.{u} p
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.baseToFunctionField f).toAlgebra
  exact ⟨X.functionField, inferInstance, inferInstance,
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.baseToFunctionField_injective f), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.modelOfStructureMorphism f, rfl⟩
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModelSupplement
