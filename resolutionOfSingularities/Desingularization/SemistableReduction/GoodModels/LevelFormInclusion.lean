import Desingularization.SemistableReduction.GoodModels.BaseModelOfPullback
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearIndependenceOverSubfield

open AlgebraicGeometry CategoryTheory
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem fieldRange_incl_le {L L' : FunctionFieldForm g K} (h : L ≤ L') : L.incl.fieldRange ≤ L'.incl.fieldRange := h.2

noncomputable def inclusionOfLE {L L' : FunctionFieldForm g K} (h : L ≤ L') : L.FormField →+* L'.FormField :=
  (RingEquiv.ofBijective L'.incl.rangeRestrictField
      ⟨fun a b hab => L'.incl.injective (congrArg Subtype.val hab),
       fun y => by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩⟩).symm.toRingHom.comp
    ((Subfield.inclusion (fieldRange_incl_le h)).comp L.incl.rangeRestrictField)

theorem incl_inclusionOfLE {L L' : FunctionFieldForm g K} (h : L ≤ L') (y : L.FormField) : L'.incl (inclusionOfLE h y) = L.incl y := by
  set e := RingEquiv.ofBijective L'.incl.rangeRestrictField
      ⟨fun a b hab => L'.incl.injective (congrArg Subtype.val hab),
       fun y => by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩⟩ with he
  have h1 : L'.incl.rangeRestrictField (inclusionOfLE h y) = (Subfield.inclusion (fieldRange_incl_le h)) (L.incl.rangeRestrictField y) := by
    show e (e.symm _) = _
    exact e.apply_symm_apply _
  exact congrArg Subtype.val h1

end

def TensorExtensionEmbedding : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldForm g K) (h : L ≤ L')
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (κ : O ≃+* L.valuation.integer)
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (κ' : O' ≃+* L'.valuation.integer),
    (∀ a : O, ((κ' (algebraMap O O' a) : L'.E) : g.Eb) = ((κ a : L.E) : g.Eb)) → Module.Finite O O' →
  ∀ (A : Type u) [CommRing A] [Algebra O A] (θ : A →+* L.FormField), Function.Injective θ →
    (∀ a : O, θ (algebraMap O A a) = algebraMap L.E L.FormField (κ a : L.E)) →
    ∀ (Θ : A ⊗[O] O' →+* L'.FormField),
      (∀ a : A, Θ (a ⊗ₜ 1) = inclusionOfLE h (θ a)) → (∀ y : O', Θ (1 ⊗ₜ y) = algebraMap L'.E L'.FormField (κ' y : L'.E)) →
      Function.Injective Θ ∧
        ((∀ z : L.FormField, ∃ a b : A, θ b ≠ 0 ∧ z = θ a / θ b) → ∀ z : L'.FormField, ∃ a b, Θ b ≠ 0 ∧ z = Θ a / Θ b)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
