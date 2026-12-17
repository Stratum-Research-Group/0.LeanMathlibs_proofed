import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.ProjectiveCoordinateCharts
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ProjectiveCoordinates

theorem awayToSection_algebraMap_eq_toSpec_appLE (Λ : Type u) [CommRing Λ] (N : ℕ) (a : Fin (N + 1)) :
    CommRingCat.ofHom ((algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0)
        (Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ) (MvPolynomial.X a))).comp
        (algebraMap Λ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0))) ≫
      Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ) (MvPolynomial.X a) =
    (Scheme.ΓSpecIso (CommRingCat.of Λ)).inv ≫
      (projectiveSpaceOfDim.toSpec Λ N).appLE ⊤ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ)
        (MvPolynomial.X a)) le_top := by
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ
  have h0 := Proj.awayι_toSpecZero 𝒜 (MvPolynomial.X a) (X_mem_degree_one Λ N a) one_pos
  rw [← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Iso.inv_comp_eq, Proj.basicOpenIsoSpec_hom] at h0
  have h1 : (Proj.basicOpen 𝒜 (MvPolynomial.X a)).ι ≫ projectiveSpaceOfDim.toSpec Λ N = Proj.basicOpenToSpec 𝒜 (MvPolynomial.X a) ≫ Spec.map (CommRingCat.ofHom
      ((algebraMap (𝒜 0) (Away 𝒜 (MvPolynomial.X a))).comp (algebraMap Λ (𝒜 0)))) := by
    rw [projectiveSpaceOfDim.toSpec, reassoc_of% h0, ← Spec.map_comp]
    rfl
  have h2 := congrArg Scheme.Hom.appTop h1
  simp only [Scheme.Hom.comp_appTop] at h2
  have h4 : (projectiveSpaceOfDim.toSpec Λ N).appTop ≫ (Proj.basicOpen 𝒜 (MvPolynomial.X a)).ι.appTop ≫ (Proj.basicOpen 𝒜 (MvPolynomial.X a)).topIso.hom = (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom
      ((algebraMap (𝒜 0) (Away 𝒜 (MvPolynomial.X a))).comp (algebraMap Λ (𝒜 0))) ≫
        Proj.awayToSection 𝒜 (MvPolynomial.X a) := by
    rw [← Category.assoc, h2, Category.assoc, show (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X a)).appTop =
      (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X a)).app ⊤ from rfl, Proj.basicOpenToSpec_app_top]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality_assoc]
  have h5 : (projectiveSpaceOfDim Λ N).presheaf.map (homOfLE (le_top : Proj.basicOpen 𝒜 (MvPolynomial.X a) ≤ projectiveSpaceOfDim.toSpec Λ N ⁻¹ᵁ ⊤)).op = (Proj.basicOpen 𝒜 (MvPolynomial.X a)).ι.appTop ≫ (Proj.basicOpen 𝒜 (MvPolynomial.X a)).topIso.hom := by
    simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    rfl
  dsimp only [Scheme.Hom.appLE]
  rw [Iso.eq_inv_comp, ← h4, ← h5]
  rfl

theorem map_mem_adjoin_range_coordinateRatio {Λ : Type u} [CommRing Λ] (N : ℕ) {K : Type u} [CommRing K] [Algebra Λ K]
    (a : Fin (N + 1))
    (τ : Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ)
      (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) Λ) →+* K)
    (hτ : ∀ c : Λ, τ (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0) _
      (algebraMap Λ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0) c)) = algebraMap Λ K c) (y) :
    τ y ∈ Algebra.adjoin Λ (Set.range fun i => τ (coordinateRatio Λ N a i)) := by
  have hy : y ∈ (⊤ : Submodule (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ 0)
    (Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Λ)
      (MvPolynomial.X a : MvPolynomial (Fin (N + 1)) Λ))) := trivial
  rw [← Away.span_mk_prod_pow_eq_top (X_mem_degree_one Λ N a) MvPolynomial.X (adjoin_range_X_eq_top Λ N)
    (fun _ => 1) (X_mem_degree_one Λ N)] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, ai, hai, rfl⟩ := hz
    have hn : ∑ i, ai i = n := by simpa using hai
    rw [away_mk_prod_X_pow_eq_prod_coordinateRatio_pow _ N a n ai hn, map_prod]
    exact Subalgebra.prod_mem _ fun i _ => by
      rw [map_pow]; exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  | zero => rw [map_zero]; exact zero_mem _
  | add z t _ _ hz ht => rw [map_add]; exact add_mem hz ht
  | smul c z _ hz =>
    obtain ⟨c', rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceProper.algebraMap_homogeneousSubmodule_zero_surjective Λ N c
    rw [Algebra.smul_def, map_mul]
    refine mul_mem ?_ hz
    have h2 := Subalgebra.algebraMap_mem
      (Algebra.adjoin Λ (Set.range fun i => τ (coordinateRatio Λ N a i))) c'
    rw [← hτ c'] at h2
    exact h2
end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.ProjectiveCoordinateCharts
