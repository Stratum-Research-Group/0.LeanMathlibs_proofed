import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.AwayToField
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ProjectiveCoordinateCharts
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ProjectiveCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra (Λ) K] [FaithfulSMul (Λ) K]
  {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S (Λ) K) {N : ℕ} (j : S ⟶ projectiveSpaceOfDim (Λ) N)

theorem awayToSection_surjective (a : Fin (N + 1))
    (r : Γ(projectiveSpaceOfDim (Λ) N, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a))) :
    ∃ y, (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a)).hom y = r := by
  let e := Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
    (MvPolynomial.X a) (X_mem_degree_one (Λ) N a) one_pos
  refine ⟨e.inv.hom r, ?_⟩
  rw [← Proj.basicOpenIsoAway_hom _ _ (X_mem_degree_one (Λ) N a) one_pos, ← ConcreteCategory.comp_apply,
    e.inv_hom_id]
  rfl

noncomputable def coordinateInField (a₀ : Fin (N + 1))
    (h₀ : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a₀)) (i : Fin (N + 1)) : K :=
  awayToField M j _ h₀ (coordinateRatio _ N a₀ i)

variable (a₀ : Fin (N + 1))
  (h₀ : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a₀))

theorem coordinateInField_ne_zero (a : Fin (N + 1))
    (ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a)) : coordinateInField M j a₀ h₀ a ≠ 0 := by
  intro h
  have := awayToField_coordinateRatio_mul M j a a₀ a₀ ha h₀
  rw [coordinateRatio_self, map_one] at this
  simp only [coordinateInField] at h
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem awayToField_coordinateRatio (a i : Fin (N + 1))
    (ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a)) : awayToField M j _ ha (coordinateRatio _ N a i) = coordinateInField M j a₀ h₀ i / coordinateInField M j a₀ h₀ a := by
  rw [eq_div_iff (coordinateInField_ne_zero M j a₀ h₀ a ha)]
  exact awayToField_coordinateRatio_mul M j a a₀ i ha h₀

noncomputable def chartSubalgebra (a : Fin (N + 1)) : Subalgebra (Λ) K :=
  Algebra.adjoin (Λ) (Set.range fun i => coordinateInField M j a₀ h₀ i / coordinateInField M j a₀ h₀ a)

theorem awayToField_mem_chartSubalgebra (hj : j ≫ projectiveSpaceOfDim.toSpec Λ N = M.s) (a : Fin (N + 1))
    (ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a)) (y) : awayToField M j _ ha y ∈ chartSubalgebra M j a₀ h₀ a := by
  have := map_mem_adjoin_range_coordinateRatio N a (awayToField M j _ ha) (awayToField_algebraMap M j hj a ha) y
  have e : (Set.range fun i => awayToField M j _ ha (coordinateRatio (Λ) N a i)) =
      Set.range fun i => coordinateInField M j a₀ h₀ i / coordinateInField M j a₀ h₀ a := by
    congr 1; funext i; exact awayToField_coordinateRatio M j a₀ h₀ a i ha
  rw [e] at this
  exact this

theorem point_mem_spec_chartSubalgebra [IsImmersion j] (hj : j ≫ projectiveSpaceOfDim.toSpec Λ N = M.s) (x : S) (a : Fin (N + 1))
    (hx : j.base x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a)) : M.point x ∈ spec (chartSubalgebra M j a₀ h₀ a) := by
  have ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a) := genericPoint_mem (show x ∈ j ⁻¹ᵁ _ from hx)
  have hω : ∀ r, projectiveSectionsToField M j _ ha r ∈ chartSubalgebra M j a₀ h₀ a := fun r => by
    obtain ⟨y, rfl⟩ := awayToSection_surjective a r
    exact awayToField_mem_chartSubalgebra M j a₀ h₀ hj a ha y
  have hωpt : ∀ r, projectiveSectionsToField M j _ ha r ∈ M.point x := fun r => (mem_point_iff M).2 ⟨_, stalkToField_stalkMap_germ M j x _ hx r⟩
  refine NormalAffineChart.mem_spec_iff.2 ⟨NormalAffineChart.isLocalSubalgebra_iff.2 inferInstance, ?_, ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    show coordinateInField M j a₀ h₀ i / coordinateInField M j a₀ h₀ a ∈ M.point x
    rw [← awayToField_coordinateRatio M j a₀ h₀ a i ha]
    exact hωpt _
  · intro z hz
    obtain ⟨t, rfl⟩ := (mem_point_iff M).1 hz
    obtain ⟨y, rfl⟩ := j.stalkMap_surjective x t
    have hU := Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a) (X_mem_degree_one _ N a) one_pos
    let _ := (projectiveSpaceOfDim (Λ) N).presheaf.algebra_section_stalk
      (U := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (MvPolynomial.X a))
      ⟨j.base x, hx⟩
    have hL := hU.isLocalization_stalk ⟨j.base x, hx⟩
    obtain ⟨⟨r, u⟩, hy⟩ := IsLocalization.mk'_surjective
      (hU.primeIdealOf ⟨j.base x, hx⟩).asIdeal.primeCompl y
    change IsLocalization.mk' _ r u = y at hy
    have hspec := IsLocalization.mk'_spec ((projectiveSpaceOfDim (Λ) N).presheaf.stalk (j.base x)) r u
    rw [hy] at hspec
    have hunit := IsLocalization.map_units ((projectiveSpaceOfDim (Λ) N).presheaf.stalk (j.base x)) u
    have hU' : IsUnitIn (M.point x) (projectiveSectionsToField M j _ ha u) := by
      rw [← stalkToField_stalkMap_germ M j x _ hx u, isUnitIn_point_stalkToField_iff M]
      exact hunit.map _
    have e1 : stalkToField M x ((j.stalkMap x).hom y) * projectiveSectionsToField M j _ ha u = projectiveSectionsToField M j _ ha r := by
      rw [← stalkToField_stalkMap_germ M j x _ hx u, ← stalkToField_stalkMap_germ M j x _ hx r, ← map_mul, ← map_mul]
      exact congrArg (fun w => stalkToField M x ((j.stalkMap x).hom w)) hspec
    refine ⟨projectiveSectionsToField M j _ ha r, hω r, projectiveSectionsToField M j _ ha u, hω u, hU', ?_⟩
    rw [eq_div_iff hU'.2.1, e1]
end ProjectiveCoordinateCharts
end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
