import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.TrdegAndKrullDimension
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
namespace DegreeZeroModels
universe u
variable {k : Type u} [Field k]

section
variable {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToSections (U : X.Opens) : k →+* Γ(X, U) :=
  (s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

lemma baseFieldToSections_finiteType [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) : (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToSections s U).FiniteType := by
  have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType s inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  exact h1.comp (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)

lemma algebraMap_comp_baseFieldToSections [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).comp (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToSections s U) = Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToFunctionField s := by
  ext x
  simp only [baseFieldToSections, baseFieldToFunctionField, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
  exact X.presheaf.germ_res_apply _ _ _ _
end

theorem trdeg_functionField_le_of_topologicalKrullDim_le {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]
    (n : ℕ) (h : topologicalKrullDim X ≤ n) :
    @Algebra.trdeg k X.functionField _ _ (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToFunctionField s).toAlgebra ≤ n := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra k Γ(X, U) := (baseFieldToSections s U).toAlgebra
  let : Algebra k X.functionField := (baseFieldToFunctionField s).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := baseFieldToSections_finiteType s hU
  have : IsFractionRing Γ(X, U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : Algebra.IsAlgebraic Γ(X, U) X.functionField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(X, U))
  have : IsScalarTower k Γ(X, U) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (algebraMap_comp_baseFieldToSections s U).symm
  have : FaithfulSMul k Γ(X, U) :=
    (faithfulSMul_iff_algebraMap_injective k Γ(X, U)).mpr (RingHom.injective _)
  have : FaithfulSMul Γ(X, U) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective Γ(X, U) X.functionField).mpr
      (IsFractionRing.injective Γ(X, U) X.functionField)
  obtain ⟨m, hm, hmd⟩ := exists_trdeg_eq_le_ringKrullDim k Γ(X, U)
  have hdim : ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have key := trdeg_add_eq k Γ(X, U) (A := X.functionField)
  rw [trdeg_eq_zero (R := Γ(X, U)) (A := X.functionField), add_zero, hm] at key
  have hmn : m ≤ n := by exact_mod_cast hmd.trans (hdim.trans h)
  rw [← key]
  exact_mod_cast hmn

end DegreeZeroModels
end Desingularization.SemistableReduction.SchemeModels
