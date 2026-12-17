import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.PullbackOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.RegularStalk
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
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace BlowupDomination

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem exists_ideal_ne_bot {I : S.IdealSheafData} (hI : I ≠ ⊥) : ∃ U : S.affineOpens, I.ideal U ≠ ⊥ := by
  by_contra h
  push Not at h
  exact hI (Scheme.IdealSheafData.ext (funext h))

theorem genericPoint_not_mem_support {I : S.IdealSheafData} (hI : I ≠ ⊥) : genericPoint S ∉ I.support := by
  obtain ⟨U, hU⟩ := exists_ideal_ne_bot hI
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hne : (U : S.Opens) ≠ ⊥ := by
    intro h
    apply ha0
    have : Subsingleton Γ(S, (U : S.Opens)) := by
      rw [h]; exact inferInstance
    exact Subsingleton.elim _ _
  have hη : genericPoint S ∈ (U : S.Opens) := by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).mp hne
    exact ((genericPoint_spec S).mem_open_set_iff U.1.isOpen).mpr ⟨x, trivial, hx⟩
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hη]
  intro hz
  have hz' := (Scheme.mem_zeroLocus_iff _ _ _).mp hz a ha
  apply hz'
  have : Nonempty (U : S.Opens) := ⟨⟨_, hη⟩⟩
  have h0 : (S.presheaf.germ (U : S.Opens) (genericPoint S) hη).hom a ≠ 0 := by
    intro h
    exact ha0 (germ_injective_of_isIntegral S _ hη (h.trans (map_zero _).symm))
  exact (S.mem_basicOpen a _ hη).mpr (IsUnit.mk0 _ h0)
end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (f : S' ⟶ S) (U : S.Opens)

theorem exists_mem_preimage_of_isIso_restrict [IsIso (f ∣_ U)] (y : S) (hy : y ∈ U) : ∃ x : S', x ∈ f ⁻¹ᵁ U ∧ f.base x = y := by
  obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  refine ⟨x.1, x.2, ?_⟩
  have := congrArg Subtype.val hx
  rw [morphismRestrict_base_coe] at this
  exact this

theorem base_genericPoint (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] :
    f.base (genericPoint S') = genericPoint S := by
  apply ((genericPoint_spec S).eq ?_).symm
  show closure {f.base (genericPoint S')} = (⊤ : Set S)
  have hsub : (U : Set S) ⊆ closure {f.base (genericPoint S')} := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := exists_mem_preimage_of_isIso_restrict f U y hy
    rw [← specializes_iff_mem_closure]
    exact ((genericPoint_spec S').specializes (Set.mem_univ x)).map f.continuous
  have := closure_mono hsub
  rw [hU.closure_eq, closure_closure] at this
  exact Set.eq_univ_of_univ_subset this

theorem genericPoint_mem_preimage (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : genericPoint S' ∈ f ⁻¹ᵁ U := by
  show f.base (genericPoint S') ∈ U
  rw [base_genericPoint f U hU]
  obtain ⟨y, hy⟩ := hU.nonempty
  exact ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

noncomputable def functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : S.functionField ⟶ S'.functionField :=
  S.presheaf.stalkSpecializes (specializes_of_eq (base_genericPoint f U hU)) ≫ f.stalkMap (genericPoint S')

instance instIsIsoFunctionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] : IsIso (functionFieldMap f U hU) := by
  have e := morphismRestrictStalkMap f U ⟨genericPoint S', genericPoint_mem_preimage f U hU⟩
  have h1 : IsIso ((f ∣_ U).stalkMap ⟨genericPoint S', genericPoint_mem_preimage f U hU⟩) :=
    ((isIso_iff_isIso_stalkMap _).mp inferInstance).2 _
  have h2 : IsIso (f.stalkMap (genericPoint S')) := by
    have := Arrow.iso_w e
    simp only [Arrow.mk_hom] at this
    rw [this]; infer_instance
  have h3 : IsIso (S.presheaf.stalkSpecializes (specializes_of_eq (base_genericPoint f U hU))) :=
    (show IsIso (S.presheaf.stalkCongr (Inseparable.of_eq (base_genericPoint f U hU))).inv from inferInstance)
  unfold functionFieldMap
  infer_instance

theorem stalkToFunctionField_comp_functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (x' : S') :
    stalkToFunctionField (f.base x') ≫ functionFieldMap f U hU = f.stalkMap x' ≫ stalkToFunctionField x' := by
  simp only [functionFieldMap, stalkToFunctionField]
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
    ← Scheme.Hom.stalkSpecializes_stalkMap f (genericPoint S') x'
      ((genericPoint_spec S').specializes (Set.mem_univ x'))]

theorem functionFieldMap_stalkToFunctionField_apply (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (x' : S') (a : S.presheaf.stalk (f.base x')) :
    (functionFieldMap f U hU).hom ((stalkToFunctionField (f.base x')).hom a) = (stalkToFunctionField x').hom ((f.stalkMap x').hom a) := by
  rw [← CommRingCat.comp_apply, stalkToFunctionField_comp_functionFieldMap, CommRingCat.comp_apply]

theorem germ_comp_functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (V : S.Opens) (hV : genericPoint S ∈ V) :
    S.presheaf.germ V (genericPoint S) hV ≫ functionFieldMap f U hU =
      f.app V ≫ S'.presheaf.germ (f ⁻¹ᵁ V) (genericPoint S')
        (by show f.base _ ∈ V; rw [base_genericPoint f U hU]; exact hV) := by
  simp only [functionFieldMap]
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

theorem functionFieldMap_germ_apply (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (V : S.Opens) (hV : genericPoint S ∈ V) (a : Γ(S, V)) :
    (functionFieldMap f U hU).hom ((S.presheaf.germ V (genericPoint S) hV).hom a) =
      (S'.presheaf.germ (f ⁻¹ᵁ V) (genericPoint S') (by show f.base _ ∈ V; rw [base_genericPoint f U hU]; exact hV)).hom
        ((f.app V).hom a) := by
  rw [← CommRingCat.comp_apply, germ_comp_functionFieldMap, CommRingCat.comp_apply]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U : S.Opens) (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] [IsProper f]

noncomputable def functionFieldEquiv : S.functionField ≃+* S'.functionField := (asIso (functionFieldMap f U hU)).commRingCatIsoToRingEquiv

theorem functionFieldEquiv_apply (a : S.functionField) : functionFieldEquiv f U hU a = (functionFieldMap f U hU).hom a := rfl

noncomputable def modelOfIsIsoOnDense : FunctionFieldModel S' k K where
  s := f ≫ M.s
  ft := by have := M.ft; infer_instance
  qc := by have := M.qc; infer_instance
  sep := by have := M.sep; infer_instance
  φ := M.φ.comp (functionFieldEquiv f U hU).symm.toRingHom
  bij := M.bij.comp (functionFieldEquiv f U hU).symm.bijective
  kcomp := by
    intro c
    rw [← M.kcomp c]
    show M.φ ((functionFieldEquiv f U hU).symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, functionFieldEquiv_apply, functionFieldMap_germ_apply f U hU ⊤ trivial]
    rfl

theorem modelOfIsIsoOnDense_structureMorphism : (modelOfIsIsoOnDense M f U hU).s = f ≫ M.s := rfl

theorem modelOfIsIsoOnDense_functionFieldHom (a : S'.functionField) : (modelOfIsIsoOnDense M f U hU).φ a = M.φ ((functionFieldEquiv f U hU).symm a) := rfl

theorem isFunctionFieldCompatible_modelOfIsIsoOnDense : IsFunctionFieldCompatible M (modelOfIsIsoOnDense M f U hU) f := by
  intro x' a
  rw [modelOfIsIsoOnDense_functionFieldHom]
  congr 1
  rw [RingEquiv.symm_apply_eq, functionFieldEquiv_apply]
  exact (functionFieldMap_stalkToFunctionField_apply f U hU x' a).symm
end
end BlowupDomination
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
