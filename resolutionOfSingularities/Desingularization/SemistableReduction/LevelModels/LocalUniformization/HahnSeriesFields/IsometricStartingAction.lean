import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionInverse
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]
  {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : AbsorbingWords.RealHahnSeriesField κ} {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)}
  {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ}

theorem exists_isometric_algEquiv_eq_startingAction (hBig : IsLargeExtension k (AbsorbingWords.RealHahnSeriesField κ)) (hHenselizationIsImmediate : HenselianValuations.HenselizationIsImmediateField k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (H : StandingHypotheses Ch j r u)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ParamPolyRing K u) (AbsorbingWords.RealHahnSeriesField κ) (maxIdealExtension K u)) (ha : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinParams (K ⊔ k⟮u⟯) a) < Cardinal.aleph0) (j₀ : Fin N) :
    ∃ g : AbsorbingWords.RealHahnSeriesField κ ≃ₐ[k] AbsorbingWords.RealHahnSeriesField κ, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧
      g '' henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) = henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)),
        g x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val
          (1 * a j₀) x) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)),
        g.symm x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val
          (-1 * a j₀) x) := by
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hsp : ‖(1 : AbsorbingWords.RealHahnSeriesField κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsm : ‖(-1 : AbsorbingWords.RealHahnSeriesField κ) * a j₀‖ ≤ 1 := by rw [norm_mul, norm_neg, norm_one, one_mul, haj]
  obtain ⟨ψ, hψ1, hψ2, hψ3, -⟩ := exists_extension_startingAction_fixing_params (Ch := Ch) (j := j) H ha hu hsp
  obtain ⟨ψm, hψm1, hψm2, -, -⟩ := exists_extension_startingAction_fixing_params (Ch := Ch) (j := j) H ha hu hsm
  obtain ⟨g, hg1, hg2⟩ := hBig.ext (adjoinParams (K ⊔ k⟮u⟯) a) hfin ψ hψ3
  have hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)),
      g x = startingAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val
        (1 * a j₀) x := fun x => by
    have e1 := hg2 (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x)
    rw [IntermediateField.coe_inclusion] at e1
    exact e1.trans (hψ1 x)
  have hga : ∀ i, g (a i) = a i := fun i => (hg2 ⟨a i, param_mem_adjoinParams_sup K u a i⟩).trans (hψ2 i)
  have hgsK := algEquiv_symm_eq_startingAction_neg H haj.le g hg1 (hga j₀) hgK
  have hgsa : ∀ i, g.symm (a i) = a i := fun i => by rw [← hga i, AlgEquiv.symm_apply_apply, hga]
  have hgsL := symm_comp_val_eq_of_eq_startingAction H hsm g hgsK hgsa ψm hψm1 hψm2
  have hgL : ∀ x ∈ adjoinParams (K ⊔ k⟮u⟯) a, g x ∈ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) := fun x hx => by
    have e1 := hg2 ⟨x, hx⟩
    have e2 := apply_mem_henselization hHenselizationIsImmediate hHF H (Or.inl rfl) hstd hS (param_mem_adjoinParams_sup K u a j₀) haj.le ψ hψ1 hψ2 ⟨x, hx⟩
    rw [← e1] at e2
    exact e2
  have hgsL' : ∀ x ∈ adjoinParams (K ⊔ k⟮u⟯) a, g.symm x ∈ henselization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) :=
    fun x hx => by
      have e1 := congrArg (fun φ : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] AbsorbingWords.RealHahnSeriesField κ => φ ⟨x, hx⟩) hgsL
      have e2 := apply_mem_henselization hHenselizationIsImmediate hHF H (Or.inr rfl) hstd hS (param_mem_adjoinParams_sup K u a j₀) haj.le ψm hψm1
        hψm2 ⟨x, hx⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e1
      rw [← e1] at e2
      exact e2
  have hgs1 : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    rw [← hg1 (g.symm z), AlgEquiv.apply_symm_apply]
  refine ⟨g, hg1, hga, Set.Subset.antisymm (image_henselization_subset hHenselizationIsImmediate g hg1 _ hgL) fun y hy => ?_, hgK, hgsK⟩
  exact ⟨g.symm y, image_henselization_subset hHenselizationIsImmediate g.symm hgs1 _ hgsL' ⟨y, hy, rfl⟩, by simp⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
