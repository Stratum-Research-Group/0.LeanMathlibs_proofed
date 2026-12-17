import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ResidueSubalgebra
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y] (M : FunctionFieldModel S k K) (ι : Y ⟶ S) [IsClosedImmersion ι]
variable (ρ : M.point (ι.base (genericPoint Y)) →ₐ[k] KH)

noncomputable def stalkToResidueField : S.presheaf.stalk (ι.base (genericPoint Y)) →+* KH :=
  ρ.toRingHom.comp (stalkEquivPoint M (ι.base (genericPoint Y))).toRingHom

theorem stalkToResidueField_apply (a : S.presheaf.stalk (ι.base (genericPoint Y))) :
    stalkToResidueField M ι ρ a = ρ (stalkEquivPoint M (ι.base (genericPoint Y)) a) := rfl

noncomputable def stalkToFunctionField : S.presheaf.stalk (ι.base (genericPoint Y)) →+* Y.functionField :=
  (ι.stalkMap (genericPoint Y)).hom

theorem stalkToFunctionField_surjective : Function.Surjective (stalkToFunctionField ι) := ι.stalkMap_surjective (genericPoint Y)

variable {ρ}

theorem ker_stalkToFunctionField_le (hρ : IsResidueMap _ ρ) : RingHom.ker (stalkToFunctionField ι) ≤ RingHom.ker (stalkToResidueField M ι ρ) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [stalkToResidueField_apply, hρ.2]
  intro hU
  have h1 : IsUnit a := (FunctionFieldModels.AffineSectionSubalgebra.isUnitIn_point_stalkToField_iff M _ a).1 hU
  have h2 : IsUnit (stalkToFunctionField ι a) := h1.map _
  rw [ha] at h2
  exact not_isUnit_zero h2

noncomputable def functionFieldHom (hρ : IsResidueMap _ ρ) : Y.functionField →+* KH :=
  (stalkToFunctionField ι).liftOfRightInverse _ (Function.rightInverse_surjInv (stalkToFunctionField_surjective ι)) ⟨stalkToResidueField M ι ρ, ker_stalkToFunctionField_le M ι hρ⟩

theorem functionFieldHom_stalkToFunctionField (hρ : IsResidueMap _ ρ) (a : S.presheaf.stalk (ι.base (genericPoint Y))) :
    functionFieldHom M ι hρ (stalkToFunctionField ι a) = stalkToResidueField M ι ρ a :=
  (stalkToFunctionField ι).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (stalkToFunctionField_surjective ι)) ⟨stalkToResidueField M ι ρ, ker_stalkToFunctionField_le M ι hρ⟩ a

theorem functionFieldHom_bijective (hρ : IsResidueMap _ ρ) : Function.Bijective (functionFieldHom M ι hρ) := by
  refine ⟨(functionFieldHom M ι hρ).injective, fun t => ?_⟩
  obtain ⟨b, rfl⟩ := hρ.1 t
  obtain ⟨a, rfl⟩ := (stalkEquivPoint M _).surjective b
  exact ⟨stalkToFunctionField ι a, functionFieldHom_stalkToFunctionField M ι hρ a⟩

theorem genericPoint_specializes (y : Y) : ι.base (genericPoint Y) ⤳ ι.base y :=
  ι.base.hom.map_specializes ((genericPoint_spec Y).specializes (Set.mem_univ y))

theorem functionFieldHom_stalkMap (hρ : IsResidueMap _ ρ) (y : Y) (a : S.presheaf.stalk (ι.base y)) :
    functionFieldHom M ι hρ ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((ι.stalkMap y).hom a)) =
      stalkToResidueField M ι ρ ((S.presheaf.stalkSpecializes (genericPoint_specializes ι y)).hom a) := by
  rw [← functionFieldHom_stalkToFunctionField M ι hρ]
  congr 1
  exact (Scheme.Hom.stalkSpecializes_stalkMap_apply ι (genericPoint Y) y
    ((genericPoint_spec Y).specializes (Set.mem_univ y)) a).symm

theorem stalkToResidueField_algebraMap (c : k) (a : S.presheaf.stalk (ι.base (genericPoint Y)))
    (ha : stalkToField M _ a = algebraMap k K c) : stalkToResidueField M ι ρ a = algebraMap k KH c := by
  rw [stalkToResidueField_apply, ← ρ.commutes c]
  congr 1
  exact Subtype.ext ha

noncomputable def closureModel (hρ : IsResidueMap _ ρ) : FunctionFieldModel Y k KH where
  s := ι ≫ M.s
  ft := by have := M.ft; infer_instance
  qc := by have := M.qc; infer_instance
  sep := by have := M.sep; infer_instance
  φ := functionFieldHom M ι hρ
  bij := functionFieldHom_bijective M ι hρ
  kcomp := by
    intro c
    set b := M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) with hb
    have h1 : (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
        ((ι ≫ M.s).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
        stalkToFunctionField ι ((S.presheaf.germ ⊤ (ι.base (genericPoint Y)) trivial).hom b) := by
      rw [stalkToFunctionField]
      erw [Scheme.Hom.germ_stalkMap_apply]
      simp [hb]
      rfl
    rw [h1, functionFieldHom_stalkToFunctionField]
    apply stalkToResidueField_algebraMap
    rw [← M.kcomp c]
    simp only [stalkToField, RingHom.comp_apply]
    exact congrArg M.φ (stalkToFunctionField_germ _ ⊤ _ _)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ClosureModel
