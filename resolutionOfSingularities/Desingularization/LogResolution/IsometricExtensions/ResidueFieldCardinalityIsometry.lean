import Desingularization.LogResolution.IsometricExtensions.NormResidueField
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

universe u
namespace Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry

theorem norm_sub_le_max {F : Type*} [NormedField F] [IsUltrametricDist F] (a b : F) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max a (-b)

theorem mk_normResidueField_le_of_isometry {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := by
  classical
  choose x hx1 hxr using fun a : Desingularization.NonarchimedeanAnalysis.NormResidueField P => exists_norm_le_one_residue_eq a
  refine Cardinal.mk_le_of_injective (f := fun a => residue (i (x a))) fun a b hab => ?_
  have ha : ‖i (x a)‖ ≤ 1 := by rw [hi]; exact hx1 a
  have hb : ‖i (x b)‖ ≤ 1 := by rw [hi]; exact hx1 b
  have h0 : residue (i (x a) - i (x b)) = 0 := by
    rw [residue_sub ha hb]
    exact sub_eq_zero.2 hab
  have hlt : ‖i (x a) - i (x b)‖ < 1 :=
    (residue_eq_zero_iff (by
      calc ‖i (x a) - i (x b)‖ ≤ max ‖i (x a)‖ ‖i (x b)‖ := norm_sub_le_max _ _
        _ ≤ 1 := max_le ha hb)).1 h0
  rw [← map_sub, hi] at hlt
  have h1 : residue (x a - x b) = 0 := (residue_eq_zero_iff (by
      calc ‖x a - x b‖ ≤ max ‖x a‖ ‖x b‖ := norm_sub_le_max _ _
        _ ≤ 1 := max_le (hx1 a) (hx1 b))).2 hlt
  rw [residue_sub (hx1 a) (hx1 b), sub_eq_zero, hxr, hxr] at h1
  exact h1

theorem cardLtResidueField_image_of_isometry {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {S : Set P} (hS : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (i '' S) :=
  ⟨Cardinal.mk_image_le.trans_lt (hS.1.trans_le (mk_normResidueField_le_of_isometry i hi)), hS.2.trans_le (mk_normResidueField_le_of_isometry i hi)⟩

theorem cardLtResidueField_range_comp_of_isometry {k L P Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (η : L →ₐ[k] P) (i : P →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (i.comp η)) := by
  have hr : Set.range (i.comp η) = (i : P →+* Q) '' Set.range η := by
    rw [← Set.range_comp]
    rfl
  rw [hr]
  exact cardLtResidueField_image_of_isometry (i : P →+* Q) hi h

end Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry
