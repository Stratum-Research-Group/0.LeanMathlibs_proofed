import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingAction
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin C.c}
  {r : ℝ≥0} {u : AbsorbingWords.RealHahnSeriesField κ}
  {P : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ} {s t : AbsorbingWords.RealHahnSeriesField κ}

theorem hasSameLeadingTerms_startingAction (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) : HasSameLeadingTerms P (startingAction (C := C) (j := j) (r := r) P s) := (isStartingAction_startingAction H hP hs).2

theorem isIsometricPoint_startingAction (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) (startingAction (C := C) (j := j) (r := r) P s) :=
  isIsometricPoint_iff.2 fun f => by rw [(hasSameLeadingTerms_startingAction H hP hs).norm_eq, isIsometricPoint_iff.1 hP]

theorem startingAction_apply_u (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    startingAction (C := C) (j := j) (r := r) P s ⟨u, mem_sup_adjoin_simple u⟩ = P ⟨u, mem_sup_adjoin_simple u⟩ :=
  (isStartingAction_startingAction H hP hs).1.2

variable [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]

theorem startingAction_zero (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P) :
    startingAction (C := C) (j := j) (r := r) P 0 = P := by
  refine (eq_startingAction_of_isStartingAction H hP (by simp) ⟨⟨fun f _ => by simp, fun i f _ => ?_⟩, rfl⟩).symm
  simp

theorem norm_add_le_one {s t : AbsorbingWords.RealHahnSeriesField κ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖s + t‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs ht)

theorem startingAction_add (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    startingAction (C := C) (j := j) (r := r) (startingAction (C := C) (j := j) (r := r) P t) s =
      startingAction (C := C) (j := j) (r := r) P (s + t) := by
  have h1 := (isStartingAction_startingAction H hP ht).1
  have hQ := isIsometricPoint_startingAction H hP ht
  have h2 := (isStartingAction_startingAction H hQ hs).1
  refine eq_startingAction_of_isStartingAction H hP (norm_add_le_one hs ht) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩
  · exact norm_sub_lt_of_lt_of_lt (h2.1.1 f hf) (h1.1.1 f hf)
  · rw [AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin_simple u)),
      h2.1.2 i f hf, AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin_simple u)),
      h1.1.2 i f hf, h1.2]
    split_ifs <;> ring
  · rw [h2.2, h1.2]

theorem startingAction_algEquiv_comp (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (hg : ∀ z, ‖g z‖ = ‖z‖) :
    startingAction (C := C) (j := j) (r := r) ((g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp P) (g s) =
      (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp (startingAction (C := C) (j := j) (r := r) P s) := by
  have h1 := (isStartingAction_startingAction H hP hs).1
  have hgP : IsIsometricPoint (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (K ⊔ k⟮u⟯)) ((g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp P) :=
    isIsometricPoint_iff.2 fun f => by rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, isIsometricPoint_iff.1 hP]
  refine (eq_startingAction_of_isStartingAction H hgP (by rwa [hg]) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩).symm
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

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
