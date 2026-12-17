import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleRescaling
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ}

theorem algEquiv_symm_eq_startingAction_neg (H : StandingHypotheses Ch j r u) {b : AbsorbingWords.RealHahnSeriesField κ} (hb : ‖b‖ ≤ 1) (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (hg1 : ∀ z, ‖g z‖ = ‖z‖) (hgb : g b = b)
    (hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)),
      g x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (1 * b) x)
    (x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) :
    g.symm x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (-1 * b) x := by
  have hsp : ‖(1 : AbsorbingWords.RealHahnSeriesField κ) * b‖ ≤ 1 := by rwa [one_mul]
  have hsm : ‖(-1 : AbsorbingWords.RealHahnSeriesField κ) * b‖ ≤ 1 := by rwa [norm_mul, norm_neg, norm_one, one_mul]
  have hcomp : (g : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val =
      startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val (1 * b) :=
    AlgHom.ext hgK
  have e1 := startingAction_algEquiv_comp (C := Ch) (j := j) (r := r) H isIsometricPoint_adjoinValuation_val hsm g hg1
  have e2 : g (-1 * b) = -1 * b := by rw [map_mul, map_neg, map_one, hgb]
  rw [hcomp, e2, startingAction_add H isIsometricPoint_adjoinValuation_val hsm hsp, show (-1 : AbsorbingWords.RealHahnSeriesField κ) * b + 1 * b = 0 by ring,
    startingAction_zero H isIsometricPoint_adjoinValuation_val] at e1
  have e3 := congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) →ₐ[k] AbsorbingWords.RealHahnSeriesField κ => φ x) e1
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e3
  rw [e3, AlgEquiv.symm_apply_apply]

theorem symm_comp_val_eq_of_eq_startingAction (H : StandingHypotheses Ch j r u) {s : AbsorbingWords.RealHahnSeriesField κ} (hs : ‖s‖ ≤ 1) (g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (hgsK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)),
      g.symm x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val s x)
    (hgsa : ∀ i, g.symm (a i) = a i) (ψm : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (hψm1 : ∀ x, ψm (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x) =
      startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val s x)
    (hψm2 : ∀ i, ψm ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = a i) :
    (g.symm : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp (adjoinParams (K ⊔ k⟮u⟯) a).val = ψm := by
  have hgsu : g.symm u = u := (hgsK ⟨u, mem_sup_adjoin_simple u⟩).trans (startingAction_apply_u H isIsometricPoint_adjoinValuation_val hs)
  refine ext_of_eq_on_tuple (adjoinParams_le_adjoinParams_sup K u a) (u_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) (fun x => ?_) (fun i => ?_)
  · have h0 : ((g.symm : AbsorbingWords.RealHahnSeriesField κ →ₐ[k] AbsorbingWords.RealHahnSeriesField κ).comp (adjoinParams (K ⊔ k⟮u⟯) a).val).comp
        (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) = ψm.comp (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) := by
      refine ext_of_eq_on_tuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl (fun y => ?_) (fun i => ?_)
      · have e4 := hψm1 (IntermediateField.inclusion (le_sup_adjoin_simple u) y)
        have e5 := hgsK (IntermediateField.inclusion (le_sup_adjoin_simple u) y)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 e5 ⊢
        rw [← e4] at e5
        exact e5
      · have e4 := hψm2 i
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 ⊢
        exact (hgsa i).trans e4.symm
    exact congrArg (fun φ : adjoinParams K a →ₐ[k] AbsorbingWords.RealHahnSeriesField κ => φ x) h0
  · rw [Subsingleton.elim i 0]
    have e4 := hψm1 ⟨u, mem_sup_adjoin_simple u⟩
    rw [startingAction_apply_u H isIsometricPoint_adjoinValuation_val hs] at e4
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e4 ⊢
    exact hgsu.trans e4.symm

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
