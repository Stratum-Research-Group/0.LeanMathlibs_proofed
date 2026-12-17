import Desingularization.SemistableReduction.EquivariantFamilies.GaussPointOfTuple
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem algEquiv_symm_eq_shiftAction_neg (H : ShiftHypotheses Ch j r u) {b : Desingularization.AbsorbingWords.RealHahnSeries κ} (hb : ‖b‖ ≤ 1) (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hg1 : ∀ z, ‖g z‖ = ‖z‖) (hgb : g b = b)
    (hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
      g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (1 * b) x)
    (x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) :
    g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (-1 * b) x := by
  have hsp : ‖(1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * b‖ ≤ 1 := by rwa [one_mul]
  have hsm : ‖(-1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * b‖ ≤ 1 := by rwa [norm_mul, norm_neg, norm_one, one_mul]
  have hcomp : (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (1 * b) :=
    AlgHom.ext hgK
  have e1 := shiftAction_algEquiv_comp (C := Ch) (j := j) (r := r) H isPointOverValuation_val hsm g hg1
  have e2 : g (-1 * b) = -1 * b := by rw [map_mul, map_neg, map_one, hgb]
  rw [hcomp, e2, shiftAction_shiftAction H isPointOverValuation_val hsm hsp, show (-1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * b + 1 * b = 0 by ring,
    shiftAction_zero H isPointOverValuation_val] at e1
  have e3 := congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ x) e1
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e3
  rw [e3, AlgEquiv.symm_apply_apply]

theorem algEquiv_symm_comp_val_eq (H : ShiftHypotheses Ch j r u) {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hgsK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
      g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val s x)
    (hgsa : ∀ i, g.symm (a i) = a i) (ψm : adjoinTuple (K ⊔ k⟮u⟯) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hψm1 : ∀ x, ψm (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a) x) =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val s x)
    (hψm2 : ∀ i, ψm ⟨a i, mem_adjoinTuple_sup K u a i⟩ = a i) :
    (g.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (adjoinTuple (K ⊔ k⟮u⟯) a).val = ψm := by
  have hgsu : g.symm u = u := (hgsK ⟨u, mem_sup_adjoin u⟩).trans (shiftAction_apply_u H isPointOverValuation_val hs)
  refine algHom_ext_of_eq_on_tuple (adjoinTuple_le_adjoinTuple_sup K u a) (u_mem_adjoinTuple_sup K u a) (adjoinTuple_sup_le_sup_adjoin K u a) (fun x => ?_) (fun i => ?_)
  · have h0 : ((g.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (adjoinTuple (K ⊔ k⟮u⟯) a).val).comp
        (IntermediateField.inclusion (adjoinTuple_le_adjoinTuple_sup K u a)) = ψm.comp (IntermediateField.inclusion (adjoinTuple_le_adjoinTuple_sup K u a)) := by
      refine algHom_ext_of_eq_on_tuple (le_adjoinTuple K a) (mem_adjoinTuple K a) le_rfl (fun y => ?_) (fun i => ?_)
      · have e4 := hψm1 (IntermediateField.inclusion (le_sup_adjoin u) y)
        have e5 := hgsK (IntermediateField.inclusion (le_sup_adjoin u) y)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 e5 ⊢
        rw [← e4] at e5
        exact e5
      · have e4 := hψm2 i
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 ⊢
        exact (hgsa i).trans e4.symm
    exact congrArg (fun φ : adjoinTuple K a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ x) h0
  · rw [Subsingleton.elim i 0]
    have e4 := hψm1 ⟨u, mem_sup_adjoin u⟩
    rw [shiftAction_apply_u H isPointOverValuation_val hs] at e4
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e4 ⊢
    exact hgsu.trans e4.symm

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
