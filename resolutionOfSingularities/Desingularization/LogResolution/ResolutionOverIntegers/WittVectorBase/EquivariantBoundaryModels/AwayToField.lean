import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.AwayCoordinateRatio
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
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

noncomputable def projectiveSectionsToField (V : (projectiveSpaceOfDim (Λ) N).Opens) (h : genericPoint S ∈ j ⁻¹ᵁ V) : Γ(projectiveSpaceOfDim (Λ) N, V) →+* K :=
  (sectionsToField M (j ⁻¹ᵁ V) h).comp (j.app V).hom

theorem projectiveSectionsToField_restrict {V V' : (projectiveSpaceOfDim (Λ) N).Opens} (hle : V ≤ V') (h : genericPoint S ∈ j ⁻¹ᵁ V)
    (h' : genericPoint S ∈ j ⁻¹ᵁ V') (r : Γ(projectiveSpaceOfDim (Λ) N, V')) :
    projectiveSectionsToField M j V h (((projectiveSpaceOfDim (Λ) N).presheaf.map (homOfLE hle).op).hom r) = projectiveSectionsToField M j V' h' r := by
  simp only [projectiveSectionsToField, sectionsToField, RingHom.comp_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, j.naturality_assoc,
    TopCat.Presheaf.germ_res]
  rfl

theorem stalkToField_stalkMap_germ (x : S) (V : (projectiveSpaceOfDim (Λ) N).Opens) (hx : j.base x ∈ V) (r : Γ(projectiveSpaceOfDim (Λ) N, V)) :
    stalkToField M x ((j.stalkMap x).hom (((projectiveSpaceOfDim (Λ) N).presheaf.germ V (j.base x) hx).hom r)) =
      projectiveSectionsToField M j V (genericPoint_mem (show x ∈ j ⁻¹ᵁ V from hx)) r := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.germ_stalkMap, ConcreteCategory.comp_apply]
  exact stalkToField_germ M (j ⁻¹ᵁ V) x hx ((j.app V).hom r)

noncomputable def awayToField (f : MvPolynomial (Fin (N + 1)) (Λ)) (h : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) f) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) f →+* K :=
  (projectiveSectionsToField M j _ h).comp (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) f).hom

theorem awayToField_awayMap {f g x : MvPolynomial (Fin (N + 1)) (Λ)} {m : ℕ} (hg : g ∈ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) m) (hx : x = f * g)
    (hf : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) f) (hx' : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) x)
    (y : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) f) : awayToField M j f hf y = awayToField M j x hx' (awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) hg hx y) := by
  have e := Proj.awayMap_awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) hg hx
  have e2 := congrArg (fun φ => φ.hom y) e
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e2
  simp only [awayToField, RingHom.comp_apply]
  rw [e2, projectiveSectionsToField_restrict]

theorem coordinateRatio_self (a : Fin (N + 1)) : coordinateRatio (Λ) N a a = 1 := by
  apply val_injective
  rw [coordinateRatio, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

theorem awayMap_coordinateRatio_mul (a b i : Fin (N + 1)) :
    awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (X_mem_degree_one _ N b)
        (rfl : MvPolynomial.X a * MvPolynomial.X b = _) (coordinateRatio _ N a i) *
      awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (X_mem_degree_one _ N a)
        (mul_comm (MvPolynomial.X a) (MvPolynomial.X b)) (coordinateRatio _ N b a) =
    awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ)) (X_mem_degree_one _ N a)
        (mul_comm (MvPolynomial.X a) (MvPolynomial.X b)) (coordinateRatio _ N b i) := by
  apply val_injective
  rw [val_mul]
  simp only [coordinateRatio, Away.mk, val_awayMap_mk]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

theorem awayToField_coordinateRatio_mul (a b i : Fin (N + 1))
    (ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a))
    (hb : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X b)) :
    awayToField M j _ ha (coordinateRatio _ N a i) * awayToField M j _ hb (coordinateRatio _ N b a) = awayToField M j _ hb (coordinateRatio _ N b i) := by
  have hab : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Λ))
      (MvPolynomial.X a * MvPolynomial.X b) := by
    rw [Proj.basicOpen_mul]; exact ⟨ha, hb⟩
  rw [awayToField_awayMap M j (X_mem_degree_one _ N b) rfl ha hab (coordinateRatio _ N a i),
    awayToField_awayMap M j (X_mem_degree_one _ N a) (mul_comm _ _) hb hab (coordinateRatio _ N b a),
    awayToField_awayMap M j (X_mem_degree_one _ N a) (mul_comm _ _) hb hab (coordinateRatio _ N b i), ← map_mul, awayMap_coordinateRatio_mul]

theorem awayToField_algebraMap (hj : j ≫ projectiveSpaceOfDim.toSpec Λ N = M.s) (a : Fin (N + 1))
    (ha : genericPoint S ∈ j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ)
      (MvPolynomial.X a)) (c : Λ) :
    awayToField M j _ ha (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0) _
      (algebraMap Λ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0) c)) = algebraMap Λ K c := by
  have e := congrArg (fun φ => φ.hom c) (awayToSection_algebraMap_eq_toSpec_appLE Λ N a)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  simp only [awayToField, projectiveSectionsToField, RingHom.comp_apply]
  rw [e, ← sectionsToField_baseToSections M _ ha c]
  congr 1
  simp only [baseToSections, RingHom.comp_apply]
  rw [← hj, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE]
  have h := Scheme.Hom.appLE_comp_appLE j (projectiveSpaceOfDim.toSpec Λ N) ⊤
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ) (MvPolynomial.X a))
    (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ) (MvPolynomial.X a)) le_top le_rfl
  exact congrArg (fun φ => (ConcreteCategory.hom φ) ((Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom c)) h
end ProjectiveCoordinateCharts
end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
