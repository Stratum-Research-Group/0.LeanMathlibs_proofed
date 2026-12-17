import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.IdealGermSet
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkImage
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
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace DominatingModel

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (f : S' ⟶ S) (U : S.Opens)

theorem exists_preimage_of_mem [IsIso (f ∣_ U)] (y : S) (hy : y ∈ U) : ∃ x : S', x ∈ f ⁻¹ᵁ U ∧ f.base x = y := by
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
    obtain ⟨x, -, rfl⟩ := exists_preimage_of_mem f U y hy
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
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : SeparatedModel S vk K) (f : S' ⟶ S) (U : S.Opens) (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] [IsProper f]

noncomputable def functionFieldEquiv : S.functionField ≃+* S'.functionField := (asIso (functionFieldMap f U hU)).commRingCatIsoToRingEquiv

theorem functionFieldEquiv_apply (a : S.functionField) : functionFieldEquiv f U hU a = (functionFieldMap f U hU).hom a := rfl

noncomputable def birationalModel : SeparatedModel S' vk K where
  φ := M.φ.comp (functionFieldEquiv f U hU).symm.toRingHom
  bij := M.bij.comp (functionFieldEquiv f U hU).symm.bijective
  kin := by
    intro x' c
    obtain ⟨a, ha⟩ := M.kin (f.base x') c
    refine ⟨(f.stalkMap x').hom a, ?_⟩
    rw [← ha]
    show M.φ ((functionFieldEquiv f U hU).symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, functionFieldEquiv_apply]
    exact (functionFieldMap_stalkToFunctionField_apply f U hU x' a).symm
  sep := by
    have := M.sep
    rw [show Limits.terminal.from S' = f ≫ Limits.terminal.from S from Limits.terminal.hom_ext _ _]
    infer_instance
  kinG := by
    intro c
    obtain ⟨a, ha⟩ := M.kinG c
    refine ⟨f.appTop.hom a, ?_⟩
    rw [← ha]
    show M.φ ((functionFieldEquiv f U hU).symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, functionFieldEquiv_apply, functionFieldMap_germ_apply f U hU ⊤ trivial]
    rfl

theorem birationalModel_functionFieldMap (a : S'.functionField) : (birationalModel M f U hU).φ a = M.φ ((functionFieldEquiv f U hU).symm a) := rfl

theorem isCompatible_birationalModel : IsCompatible M (birationalModel M f U hU) f := by
  intro x' a
  rw [birationalModel_functionFieldMap]
  congr 1
  rw [RingEquiv.symm_apply_eq, functionFieldEquiv_apply]
  exact (functionFieldMap_stalkToFunctionField_apply f U hU x' a).symm
end
end DominatingModel
end Desingularization.SemistableReduction.BlowupModels
