import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalk

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.SemistableReduction.SchemeModels.Normalization

open Desingularization.SemistableReduction.BallPresentations

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToFunctionField_injective (x : S) : Function.Injective (stalkToFunctionField x).hom := by
  intro a b hab
  obtain ⟨U, hU, a', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf a
  obtain ⟨V, hV, b', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf b
  have hUV : x ∈ U ⊓ V := ⟨hU, hV⟩
  have e1 := (S.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hUV a')
  have e2 := (S.presheaf.germ_res_apply (homOfLE (inf_le_right : U ⊓ V ≤ V)) x hUV b')
  rw [← e1, ← e2] at hab ⊢
  rw [_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToFunctionField_germ hUV, _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToFunctionField_germ hUV] at hab
  rw [germ_injective_of_isIntegral S _ _ hab]

theorem stalkToField_injective (x : S) : Function.Injective (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField M x) :=
  M.bij.1.comp (stalkToFunctionField_injective x)

theorem isUnit_stalkToField_iff {x : S} (a : S.presheaf.stalk x) : _root_.Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField M x a) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨b, hb⟩ := (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.mem_stalkSubalgebra_iff M).1 hinv
    refine isUnit_iff_exists_inv.mpr ⟨b, stalkToField_injective M x ?_⟩
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have hab : _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField M x a * _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField M x b = 1 := by rw [← map_mul, hb, map_one]
    refine ⟨_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField_mem_stalkSubalgebra M a, left_ne_zero_of_mul_eq_one hab, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hab]
    exact _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField_mem_stalkSubalgebra M b

theorem isLocalSubalgebra_stalkSubalgebra (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (M.stalkSubalgebra x) := by
  intro y hy
  obtain ⟨a, rfl⟩ := (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.mem_stalkSubalgebra_iff M).1 hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · exact Or.inl ((isUnit_stalkToField_iff M a).2 h)
  · refine Or.inr ?_
    have h' := (isUnit_stalkToField_iff M (1 - a)).2 h
    rwa [map_sub, map_one] at h'

noncomputable def stalkEquivStalkSubalgebra (x : S) : S.presheaf.stalk x ≃+* M.stalkSubalgebra x :=
  RingEquiv.ofBijective ((_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField M x).codRestrict (M.stalkSubalgebra x).toSubring fun a => _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField_mem_stalkSubalgebra M a)
    ⟨fun a b h => stalkToField_injective M x (congrArg Subtype.val h),
     fun y => by
      obtain ⟨a, ha⟩ := (_root_.Desingularization.SemistableReduction.SchemeModels.Normalization.mem_stalkSubalgebra_iff M).1 y.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem isIntegrallyClosed_stalk_iff (x : S) : IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkSubalgebra x) :=
  ⟨fun _ => IsIntegrallyClosed.of_equiv (stalkEquivStalkSubalgebra M x), fun _ => IsIntegrallyClosed.of_equiv (stalkEquivStalkSubalgebra M x).symm⟩

end Desingularization.SemistableReduction.SchemeModels.Normalization

