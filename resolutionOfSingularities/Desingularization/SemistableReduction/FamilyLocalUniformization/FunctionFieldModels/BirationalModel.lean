import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace ModelsOfBirational

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (f : S' ⟶ S) (U : S.Opens)

theorem exists_mem_preimage_base_eq [IsIso (f ∣_ U)] (y : S) (hy : y ∈ U) : ∃ x : S', x ∈ f ⁻¹ᵁ U ∧ f.base x = y := by
  obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  refine ⟨x.1, x.2, ?_⟩
  have := congrArg Subtype.val hx
  rw [morphismRestrict_base_coe] at this
  exact this

theorem base_genericPoint_eq (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] :
    f.base (genericPoint S') = genericPoint S := by
  apply ((genericPoint_spec S).eq ?_).symm
  show closure {f.base (genericPoint S')} = (⊤ : Set S)
  have hsub : (U : Set S) ⊆ closure {f.base (genericPoint S')} := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.exists_mem_preimage_base_eq f U y hy
    rw [← specializes_iff_mem_closure]
    exact ((genericPoint_spec S').specializes (Set.mem_univ x)).map f.continuous
  have := closure_mono hsub
  rw [hU.closure_eq, closure_closure] at this
  exact Set.eq_univ_of_univ_subset this

theorem genericPoint_mem_preimage (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : genericPoint S' ∈ f ⁻¹ᵁ U := by
  show f.base (genericPoint S') ∈ U
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU]
  obtain ⟨y, hy⟩ := hU.nonempty
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

noncomputable def functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : S.functionField ⟶ S'.functionField :=
  S.presheaf.stalkSpecializes (specializes_of_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU)) ≫ f.stalkMap (genericPoint S')

instance instIsIsoFunctionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : IsIso (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap f U hU) := by
  have e := morphismRestrictStalkMap f U ⟨genericPoint S', Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.genericPoint_mem_preimage f U hU⟩
  have h1 : IsIso ((f ∣_ U).stalkMap ⟨genericPoint S', Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.genericPoint_mem_preimage f U hU⟩) :=
    ((isIso_iff_isIso_stalkMap _).mp inferInstance).2 _
  have h2 : IsIso (f.stalkMap (genericPoint S')) := by
    have := Arrow.iso_w e
    simp only [Arrow.mk_hom] at this
    rw [this]; infer_instance
  have h3 : IsIso (S.presheaf.stalkSpecializes (specializes_of_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU))) :=
    (show IsIso (S.presheaf.stalkCongr (Inseparable.of_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU))).inv from inferInstance)
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap
  infer_instance

theorem germ_comp_functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (V : S.Opens) (hV : genericPoint S ∈ V) :
    S.presheaf.germ V (genericPoint S) hV ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap f U hU =
      f.app V ≫ S'.presheaf.germ (f ⁻¹ᵁ V) (genericPoint S')
        (by show f.base _ ∈ V; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU]; exact hV) := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap]
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

theorem functionFieldMap_germ (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (V : S.Opens) (hV : genericPoint S ∈ V) (a : Γ(S, V)) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap f U hU).hom ((S.presheaf.germ V (genericPoint S) hV).hom a) =
      (S'.presheaf.germ (f ⁻¹ᵁ V) (genericPoint S') (by show f.base _ ∈ V; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.base_genericPoint_eq f U hU]; exact hV)).hom
        ((f.app V).hom a) := by
  rw [← CommRingCat.comp_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.germ_comp_functionFieldMap, CommRingCat.comp_apply]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S' ⟶ S) (U : S.Opens) (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] [IsProper f]

noncomputable def functionFieldEquiv : S.functionField ≃+* S'.functionField := (asIso (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap f U hU)).commRingCatIsoToRingEquiv

theorem functionFieldEquiv_apply (a : S.functionField) : Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv f U hU a = (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap f U hU).hom a := rfl

noncomputable def modelOfBirational : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K where
  s := f ≫ M.s
  ft := by have := M.ft; infer_instance
  qc := by have := M.qc; infer_instance
  sep := by have := M.sep; infer_instance
  φ := M.φ.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv f U hU).symm.toRingHom
  bij := M.bij.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv f U hU).symm.bijective
  kcomp := by
    intro c
    rw [← M.kcomp c]
    show M.φ ((Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv f U hU).symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldMap_germ f U hU ⊤ trivial]
    rfl

theorem modelOfBirational_structureMorphism : (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.modelOfBirational M f U hU).s = f ≫ M.s := rfl

theorem modelOfBirational_functionFieldMap (a : S'.functionField) : (Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.modelOfBirational M f U hU).φ a = M.φ ((Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels.ModelsOfBirational.functionFieldEquiv f U hU).symm a) := rfl
end
end ModelsOfBirational
end Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
