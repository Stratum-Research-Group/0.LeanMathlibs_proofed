import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.EquivariantBoundaryLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.ModelsAndRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ReducedInverseImage
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.QuasiProjectivePointSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DominantNormalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of Λ))

noncomputable def toGlobalSections (c : Λ) : Γ(X, ⊤) := f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom c)

theorem toGlobalSections_natCast (n : ℕ) : toGlobalSections f (n : Λ) = (n : Γ(X, ⊤)) := by
  simp [toGlobalSections]

theorem mem_zeroLocus_toGlobalSections_of_mem_maximalIdeal [IsLocalRing Λ] (c : Λ) (hc : c ∈ IsLocalRing.maximalIdeal Λ) (x : X)
    (hx : f.base x = IsLocalRing.closedPoint Λ) : x ∈ X.zeroLocus (U := ⊤) {toGlobalSections f c} := by
  rw [Scheme.mem_zeroLocus_iff]
  rintro _ rfl hxb
  have h1 : x ∈ f ⁻¹ᵁ (Spec (CommRingCat.of Λ)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom c) := by
    rw [Scheme.preimage_basicOpen]; exact hxb
  have h2 : f.base x ∈ (Spec (CommRingCat.of Λ)).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom c) := h1
  rw [basicOpen_eq_of_affine, hx] at h2
  exact (PrimeSpectrum.mem_basicOpen _ _).mp h2 hc
end

section
variable {S : Scheme.{u}}

theorem map_mem_vanishingIdeal_of_subset_zeroLocus (a : Γ(S, ⊤)) (Z : Closeds S) (hZ : (Z : Set S) ⊆ S.zeroLocus (U := ⊤) {a})
    (U : S.affineOpens) : (S.presheaf.map (homOfLE le_top : (U : S.Opens) ⟶ ⊤).op).hom a ∈
      (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  by_contra hn
  have hq' : q ∈ PrimeSpectrum.basicOpen
      ((S.presheaf.map (homOfLE le_top : (U : S.Opens) ⟶ ⊤).op).hom a) := hn
  rw [← U.2.fromSpec_preimage_basicOpen] at hq'
  have h3 : U.2.fromSpec q ∈ S.basicOpen
      ((S.presheaf.map (homOfLE le_top : (U : S.Opens) ⟶ ⊤).op).hom a) := hq'
  rw [Scheme.basicOpen_res] at h3
  have h1 := hZ hq
  rw [Scheme.mem_zeroLocus_iff] at h1
  exact h1 _ rfl h3.2
end

section
variable {Λ : Type u} [CommRing Λ] {S : Scheme.{u}} [IsIntegral S] {K : Type u} [Field K] [Algebra Λ K]

theorem functionFieldHom_germ_toGlobalSections (M : FunctionFieldModel S Λ K) (c : Λ) (x : S) (U : S.Opens) (hx : x ∈ U) :
    M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom
      ((S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom (toGlobalSections M.s c)))) = algebraMap Λ K c := by
  rw [← M.kcomp c]
  congr 1
  have e1 : (S.presheaf.germ U x hx).hom ((S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom (toGlobalSections M.s c)) =
      (S.presheaf.germ ⊤ x trivial).hom (toGlobalSections M.s c) :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [e1]
  exact congrArg (fun g => g.hom (toGlobalSections M.s c))
    (TopCat.Presheaf.germ_stalkSpecializes S.presheaf (U := ⊤) trivial
      ((genericPoint_spec S).specializes (Set.mem_univ x)))

theorem algebraMap_mem_closedSubsetIdeal_of_mem_maximalIdeal [IsLocalRing Λ] (M : FunctionFieldModel S Λ K) (Z : Closeds S)
    (hZ : ∀ x ∈ (Z : Set S), M.s.base x = IsLocalRing.closedPoint Λ) (c : Λ)
    (hc : c ∈ IsLocalRing.maximalIdeal Λ) (x : S) : algebraMap Λ K c ∈ M.closedSubsetIdeal Z (M.point x) := by
  obtain ⟨U, hxU⟩ := LogRegularFrames.exists_affineOpens_mem x
  refine ⟨x, rfl, Submodule.subset_span ?_⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨U, hxU, _, map_mem_vanishingIdeal_of_subset_zeroLocus (toGlobalSections M.s c) Z
    (fun y hy => mem_zeroLocus_toGlobalSections_of_mem_maximalIdeal M.s c hc y (hZ y hy)) U, functionFieldHom_germ_toGlobalSections M c x U hxU⟩
end

section
variable {Λ : Type u} [CommRing Λ]

theorem baseToFunctionField_injective {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of Λ))
    (h : Function.Injective f.appTop) : Function.Injective (FunctionFieldModel.baseToFunctionField f) := by
  have hg := germ_injective_of_isIntegral X (genericPoint X) (U := ⊤) trivial
  have hi : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Λ)).inv).1
  exact hg.comp (h.comp hi)

theorem exists_functionFieldModel_of_injective_appTop (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of Λ))
    (hft : LocallyOfFiniteType f) (hqc : QuasiCompact f) (hsep : IsSeparated f)
    (h : Function.Injective f.appTop) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra Λ K) (_ : FaithfulSMul Λ K) (M : FunctionFieldModel X Λ K), M.s = f := by
  let := (FunctionFieldModel.baseToFunctionField f).toAlgebra
  exact ⟨X.functionField, inferInstance, inferInstance,
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (baseToFunctionField_injective f h), FunctionFieldModel.modelOfStructureMorphism f, rfl⟩
end

section
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames

theorem exists_equivariantBoundaryVariety_of_isNormalVariety {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (p : ℕ)
    [Fact p.Prime] (hpu : ¬ IsUnit (p : Λ)) (X : PointSpace Λ K) (π : IdealSheaf Λ K) (hvar : IsNormalVariety X) (hI : IsCoherentIdeal X π)
    (hp : ∀ R ∈ X, (p : K) ∈ π R) (hreg : ∀ R ∈ X, (1 : K) ∈ π R → IsRegularLocalRing R) :
    ∃ F : EquivariantBoundaryVariety Λ K 0, F.X = X ∧ F.π = π ∧ F.p = p := by
  refine ⟨EquivariantBoundaryVariety.mk X trivialGrading π hvar ?_ hI ?_ ?_ p Fact.out hpu hp ?_, rfl, rfl, rfl⟩
  · intro R hR
    obtain ⟨A, hA, hRA, hAX⟩ := exists_isNormalAffineChart_mem_spec_subset hvar hR
    exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAX⟩
  · intro A hA _ hsub
    obtain ⟨S0, -, hSA, -, hJ⟩ := hI A hA hsub
    exact ⟨S0, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hJ⟩
  · intro R hR h1
    have := hreg R hR h1
    exact isLogRegular_of_one_mem π R h1
  · intro R hR
    obtain ⟨A, hA, hRA, hAX⟩ := exists_isNormalAffineChart_mem_spec_subset hvar hR
    obtain ⟨S0, -, hSA, -, hJ⟩ := hI A hA hAX
    exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAX, S0, hSA, fun _ _ => Submodule.mem_top, hJ⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel
