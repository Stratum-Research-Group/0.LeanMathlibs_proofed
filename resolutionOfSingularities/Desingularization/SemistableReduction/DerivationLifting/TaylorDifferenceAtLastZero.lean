import Desingularization.SemistableReduction.DerivationLifting.FlowDisplacement
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def embeddedTaylorCoeffCoordsSubConst (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorEmbeddedBase Z hT (Z.us (Sum.inl l)) - C (Z.κ (Y.T.u l))

noncomputable def coeffTaylorDiffAtLastZero (l : Fin (j + 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q := subst (lastVariableZeroSubst j Z.E.Q) (embeddedTaylorCoeffCoordsSubConst Z hT l)

omit [CharP Z.E.Q p] in
lemma norm_baseCoords_le_one (l : Fin (j + 1)) : ‖(Y.T.u l : P)‖ ≤ 1 :=
  (Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 l

lemma constantCoeff_embeddedTaylorCoeffCoordsSubConst (l : Fin (j + 1)) : constantCoeff (embeddedTaylorCoeffCoordsSubConst Z hT l) = 0 := by
  rw [embeddedTaylorCoeffCoordsSubConst, map_sub, taylorEmbeddedBase, constantCoeff_taylorOfPBasis, constantCoeff_C, Z.us_eq.1 l, sub_self]

lemma norm_coeff_embeddedTaylorCoeffCoordsSubConst_le (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorCoeffCoordsSubConst Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfPBasis_sub_C_le hT Z.Kb Z.ue Z.opb_e (Z.us (Sum.inl l)) I
  rw [Z.us_eq.1 l, Z.κ_iso] at h
  exact h.trans (norm_baseCoords_le_one l)

section
variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p)
include htt htay hdec

theorem embeddedTaylorCoeffCoordsSubConst_eq_subst (l : Fin (j + 1)) : embeddedTaylorCoeffCoordsSubConst Z hT l = subst (seriesFlowAtNegLast Z) (coeffTaylorDiffAtLastZero Z hT l) := by
  have hρ : HasSubst (seriesFlowWithZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowWithZero Z)
  have hΦ : HasSubst (seriesFlowAtNegLast Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowAtNegLast Z)
  rw [coeffTaylorDiffAtLastZero, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero (constantCoeff_lastVariableZeroSubst j Z.E.Q)) hΦ]
  have e : (fun s => subst (seriesFlowAtNegLast Z) (lastVariableZeroSubst j Z.E.Q s)) = seriesFlowWithZero Z := by
    funext s
    rcases s with s | s
    · simp only [lastVariableZeroSubst, Sum.elim_inl, seriesFlowWithZero]; rw [subst_X hΦ]
    · simp only [lastVariableZeroSubst, Sum.elim_inr, seriesFlowWithZero]; rw [← coe_substAlgHom hΦ, map_zero]
  rw [e]
  have hk : coeffEmbeddingToBaseField Z (Y.T.u l) = Z.us (Sum.inl l) := Subtype.ext (Z.us_eq.1 l).symm
  have h := taylorEmbeddedBase_coeffEmbedding_eq_subst_seriesFlowWithZero Z hT htt htay hdec (Y.T.u l)
  rw [hk] at h
  rw [embeddedTaylorCoeffCoordsSubConst, subst_sub hρ, subst_C, ← h]

end

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
