import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterWeights
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShapeEvaluation
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

theorem exists_moveChain_of_isLegalShape (hc : IsAttachedSystem T S) {P₀ : K →ₐ[k] RealHahnSeriesField κ} (α₀ : Fin (M * N) → κ) (dv : Fin N → κ)
    (hdv : ∀ y : PointClass k κ v, S.L (S.xi y) ≤ residueFieldAdjoin P₀ α₀ → S.IsLegal y dv) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q : K →ₐ[k] RealHahnSeriesField κ) (hQ : Q ∈ pointsOverValuation k κ v),
    S.IsLegalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass Q hQ) →
    S.L (S.xi (pointClass Q hQ)) ≤ residueFieldAdjoin P₀ α₀ →
    ∃ (Q' : K →ₐ[k] RealHahnSeriesField κ) (hQ' : Q' ∈ pointsOverValuation k κ v),
      pointClass Q' hQ' = S.evalShape R l (fun i j => α₀ (finProdFinEquiv (i, j))) (dv j₀) (pointClass Q hQ) ∧
      S.L (S.xi (pointClass Q' hQ')) ≤ residueFieldAdjoin P₀ α₀ ∧ MoveChain T i₀ α₀ dv (IsPointWithResidueIn (v := v) P₀ α₀) l Q Q'
  | [], Q, hQ, _, hL => ⟨Q, hQ, rfl, hL, rfl⟩
  | x :: l, Q, hQ, hleg, hL => by
    have hok : ∀ Q' (hQ' : Q' ∈ pointsOverValuation k κ v), S.L (S.xi (pointClass Q' hQ')) ≤ residueFieldAdjoin P₀ α₀ →
        IsPointWithResidueIn (v := v) P₀ α₀ Q' := fun Q' hQ' h => ⟨hQ', fun c hc' => by
      rw [← hc.2.1 Q' hQ'] at hc'; exact h hc'⟩
    have hleg' := isLegalShape_of_cons R hleg
    rw [evalShape_cons]
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · have hl0 : S.IsLegal (pointClass Q hQ) fun m => α₀ (finProdFinEquiv (j, m)) := by
        have := hleg [] l (i, b) j rfl
        exact this
      have hl1 : S.IsLegal (pointClass Q hQ) fun m => (RealHahnSeriesField.C (α₀ (finProdFinEquiv (j, m)))).coeff 0 := by
        simpa only [RealHahnSeriesField.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hmv, hcl⟩ := hc.2.2.2.2 i b Q hQ (fun m => RealHahnSeriesField.C (α₀ (finProdFinEquiv (j, m))))
        (fun m => RealHahnSeriesField.norm_C_le_one _) hl1
      simp only [RealHahnSeriesField.coeff_C_zero] at hcl
      have hL' : S.L (S.xi (pointClass Q' hQ')) ≤ residueFieldAdjoin P₀ α₀ := by
        rw [← hcl]
        refine (S.L_mv (i, b) _ (pointClass Q hQ) hl0).trans (sup_le hL ?_)
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨m, rfl⟩
        exact le_sup_right (a := hT.residueIntermediateField P₀) (IntermediateField.subset_adjoin k₀ _ ⟨_, rfl⟩)
      rw [applyShapeLetter_inl, hcl] at hleg'
      obtain ⟨Q'', hQ'', e, hL'', hch⟩ := exists_moveChain_of_isLegalShape hc α₀ dv hdv l Q' hQ' hleg' hL'
      exact ⟨Q'', hQ'', e.trans (by rw [applyShapeLetter_inl, hcl]), hL'', Q', hok Q' hQ' hL', hmv, hch⟩
    · have hl0 : S.IsLegal (pointClass Q hQ) dv := hdv _ hL
      have hl1 : S.IsLegal (pointClass Q hQ) fun m => (RealHahnSeriesField.C (dv m)).coeff 0 := by
        simpa only [RealHahnSeriesField.coeff_C_zero] using hl0
      obtain ⟨Q', hQ', hmv, hcl⟩ := hc.2.2.2.2 i₀ b Q hQ (fun m => RealHahnSeriesField.C (dv m))
        (fun m => RealHahnSeriesField.norm_C_le_one _) hl1
      simp only [RealHahnSeriesField.coeff_C_zero] at hcl
      have hrho : S.mv (i₀, b) dv (pointClass Q hQ) = R.rho (if b then dv j₀ else -dv j₀) (pointClass Q hQ) := by
        cases b
        · exact move_false_eq_shift R _ dv hl0
        · exact R.rho_mv _ dv hl0
      have hL' : S.L (S.xi (pointClass Q' hQ')) ≤ residueFieldAdjoin P₀ α₀ := by
        rw [← hcl, hrho, R.rho_xi]; exact hL
      rw [applyShapeLetter_inr, ← hrho, hcl] at hleg'
      obtain ⟨Q'', hQ'', e, hL'', hch⟩ := exists_moveChain_of_isLegalShape hc α₀ dv hdv l Q' hQ' hleg' hL'
      exact ⟨Q'', hQ'', e.trans (by rw [applyShapeLetter_inr, ← hrho, hcl]), hL'', Q', hok Q' hQ' hL', hmv,
        hch⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
