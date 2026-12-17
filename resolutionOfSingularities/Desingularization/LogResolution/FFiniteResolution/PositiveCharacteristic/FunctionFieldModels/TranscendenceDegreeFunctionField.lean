import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ProjectiveVarietyModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.KrullDimTranscendenceDegree
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u
variable {k : Type u} [Field k]

section
variable {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToSections (U : X.Opens) : k →+* Γ(X, U) :=
  (s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

lemma baseFieldToSections_finiteType [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) : (baseFieldToSections s U).FiniteType := by
  refine RingHom.FiniteType.comp (s.finiteType_appLE (isAffineOpen_top _) hU _) ?_
  refine RingHom.FiniteType.of_surjective _
    (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, ?_⟩)
  simp

lemma algebraMap_comp_baseFieldToSections [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).comp (baseFieldToSections s U) = baseFieldToFunctionField s := by
  ext c
  simp only [baseFieldToSections, baseFieldToFunctionField, RingHom.comp_apply, RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE,
    Scheme.germToFunctionField]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Category.assoc,
    TopCat.Presheaf.germ_res]
  rfl
end

theorem trdeg_functionField_le_of_topologicalKrullDim_le {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]
    (n : ℕ) (h : topologicalKrullDim X ≤ n) :
    @Algebra.trdeg k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra ≤ n := by
  let _ : Algebra k X.functionField := (baseFieldToFunctionField s).toAlgebra
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let _ : Algebra k Γ(X, U) := (baseFieldToSections s U).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp (baseFieldToSections_finiteType s hU)
  have : IsScalarTower k Γ(X, U) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun (algebraMap_comp_baseFieldToSections s U) c).symm)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : FaithfulSMul Γ(X, U) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic Γ(X, U) X.functionField :=
    IsLocalization.isAlgebraic (S := X.functionField) (nonZeroDivisors Γ(X, U))
  obtain ⟨m, hm, hdim⟩ := exists_trdeg_eq_le_ringKrullDim k Γ(X, U)
  have htr : Algebra.trdeg k X.functionField = m := by
    rw [← trdeg_add_eq k Γ(X, U) (A := X.functionField), hm, _root_.trdeg_eq_zero, add_zero]
  have hU' : ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    change topologicalKrullDim (Spec Γ(X, U)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_subspace_le X U
  have hmn : (m : WithBot ℕ∞) ≤ n := hdim.trans (hU'.trans h)
  rw [htr]
  exact_mod_cast hmn

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
