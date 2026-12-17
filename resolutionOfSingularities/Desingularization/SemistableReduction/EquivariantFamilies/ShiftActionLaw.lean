import Desingularization.SemistableReduction.EquivariantFamilies.ShiftAction
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {C : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin C.c}
  {r : ℝ≥0} {u : Desingularization.AbsorbingWords.RealHahnSeries κ}
  {P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s t : Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem sameGraded_shiftAction (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) : Desingularization.AbsorbingWords.SameGraded P (shiftAction (C := C) (j := j) (r := r) P s) := (isShiftFixingGenerator_shiftAction_and_sameGraded H hP hs).2

theorem isPointOverValuation_shiftAction (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) (shiftAction (C := C) (j := j) (r := r) P s) :=
  isPointOverValuation_restrict_iff_norm_eq.2 fun f => by rw [(sameGraded_shiftAction H hP hs).norm_eq, isPointOverValuation_restrict_iff_norm_eq.1 hP]

theorem shiftAction_apply_u (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    shiftAction (C := C) (j := j) (r := r) P s ⟨u, mem_sup_adjoin u⟩ = P ⟨u, mem_sup_adjoin u⟩ :=
  (isShiftFixingGenerator_shiftAction_and_sameGraded H hP hs).1.2

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem shiftAction_zero (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P) :
    shiftAction (C := C) (j := j) (r := r) P 0 = P := by
  refine (eq_shiftAction_of_isShiftFixingGenerator H hP (by simp) ⟨⟨fun f _ => by simp, fun i f _ => ?_⟩, rfl⟩).symm
  simp

theorem norm_add_le_one {s t : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖s + t‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs ht)

theorem shiftAction_shiftAction (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    shiftAction (C := C) (j := j) (r := r) (shiftAction (C := C) (j := j) (r := r) P t) s =
      shiftAction (C := C) (j := j) (r := r) P (s + t) := by
  have h1 := (isShiftFixingGenerator_shiftAction_and_sameGraded H hP ht).1
  have hQ := isPointOverValuation_shiftAction H hP ht
  have h2 := (isShiftFixingGenerator_shiftAction_and_sameGraded H hQ hs).1
  refine eq_shiftAction_of_isShiftFixingGenerator H hP (norm_add_le_one hs ht) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩
  · exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_lt_of_lt_of_lt (h2.1.1 f hf) (h1.1.1 f hf)
  · rw [AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin u)),
      h2.1.2 i f hf, AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin u)),
      h1.1.2 i f hf, h1.2]
    split_ifs <;> ring
  · rw [h2.2, h1.2]

theorem shiftAction_algEquiv_comp (H : ShiftHypotheses C j r u) (hP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ z, ‖g z‖ = ‖z‖) :
    shiftAction (C := C) (j := j) (r := r) ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (g s) =
      (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (shiftAction (C := C) (j := j) (r := r) P s) := by
  have h1 := (isShiftFixingGenerator_shiftAction_and_sameGraded H hP hs).1
  have hgP : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯)) ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) :=
    isPointOverValuation_restrict_iff_norm_eq.2 fun f => by rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, isPointOverValuation_restrict_iff_norm_eq.1 hP]
  refine (eq_shiftAction_of_isShiftFixingGenerator H hgP (by rwa [hg]) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩).symm
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [← map_sub, hg]
    exact h1.1.1 f hf
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have := h1.1.2 i f hf
    simp only [AlgHom.comp_apply] at this
    rw [this, map_add]
    split_ifs <;> simp
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [h1.2]

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
