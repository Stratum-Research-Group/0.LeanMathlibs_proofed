import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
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
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace ModelsOfBirational

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem exists_affineOpen_ideal_ne_bot {I : S.IdealSheafData} (hI : I ≠ ⊥) : ∃ U : S.affineOpens, I.ideal U ≠ ⊥ := by
  by_contra h
  push Not at h
  exact hI (Scheme.IdealSheafData.ext (funext h))

theorem genericPoint_not_mem_support {I : S.IdealSheafData} (hI : I ≠ ⊥) : genericPoint S ∉ I.support := by
  obtain ⟨U, hU⟩ := exists_affineOpen_ideal_ne_bot hI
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

theorem stalkToFunctionField_comp_functionFieldMap (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (x' : S') :
    stalkToFunctionField (f.base x') ≫ _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap f U hU = f.stalkMap x' ≫ stalkToFunctionField x' := by
  simp only [_root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap, stalkToFunctionField]
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
    ← Scheme.Hom.stalkSpecializes_stalkMap f (genericPoint S') x'
      ((genericPoint_spec S').specializes (Set.mem_univ x'))]

theorem functionFieldMap_stalkToFunctionField (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] (x' : S') (a : S.presheaf.stalk (f.base x')) :
    (_root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldMap f U hU).hom ((stalkToFunctionField (f.base x')).hom a) = (stalkToFunctionField x').hom ((f.stalkMap x').hom a) := by
  rw [← CommRingCat.comp_apply, stalkToFunctionField_comp_functionFieldMap, CommRingCat.comp_apply]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U : S.Opens) (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] [IsProper f]

theorem compat_modelOfBirational : IsCompatible M (_root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U hU) f := by
  intro x' a
  rw [_root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational_functionFieldMap]
  congr 1
  rw [RingEquiv.symm_apply_eq, _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.functionFieldEquiv_apply]
  exact (functionFieldMap_stalkToFunctionField f U hU x' a).symm
end
end ModelsOfBirational
end Desingularization.SemistableReduction.SchemeModels

