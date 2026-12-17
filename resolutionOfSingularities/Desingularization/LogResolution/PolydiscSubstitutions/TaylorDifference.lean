import Desingularization.LogResolution.PolydiscSubstitutions.FlowDisplacement
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def coeffTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorEmbeddedCoords Z hT (Z.us (Sum.inl l)) - C (Z.κ (Y.T.u l))

noncomputable def taylorDifferenceAtZero (l : Fin (j + 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q := subst (substInrZero j Z.E.Q) (coeffTaylorDifference Z hT l)

omit [CharP Z.E.Q p] in
lemma norm_baseCoords_le_one (l : Fin (j + 1)) : ‖(Y.T.u l : P)‖ ≤ 1 :=
  (Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 l

lemma constantCoeff_coeffTaylorDifference (l : Fin (j + 1)) : constantCoeff (coeffTaylorDifference Z hT l) = 0 := by
  rw [coeffTaylorDifference, map_sub, taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_C, Z.us_eq.1 l, sub_self]

lemma norm_coeff_coeffTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.ue Z.opb_e (Z.us (Sum.inl l)) I
  rw [Z.us_eq.1 l, Z.κ_iso] at h
  exact h.trans (norm_baseCoords_le_one l)

section
variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem coeffTaylorDifference_eq_subst (l : Fin (j + 1)) : coeffTaylorDifference Z hT l = subst (flowSeriesSubst Z) (taylorDifferenceAtZero Z hT l) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  rw [taylorDifferenceAtZero, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q)) hΦ]
  have e : (fun s => subst (flowSeriesSubst Z) (substInrZero j Z.E.Q s)) = flowSeriesSumZero Z := by
    funext s
    rcases s with s | s
    · simp only [substInrZero, Sum.elim_inl, flowSeriesSumZero]; rw [subst_X hΦ]
    · simp only [substInrZero, Sum.elim_inr, flowSeriesSumZero]; rw [← coe_substAlgHom hΦ, map_zero]
  rw [e]
  have hk : coeffFieldEmbeddingToCoeffSubfield Z (Y.T.u l) = Z.us (Sum.inl l) := Subtype.ext (Z.us_eq.1 l).symm
  have h := taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst Z hT htt htay hdec (Y.T.u l)
  rw [hk] at h
  rw [coeffTaylorDifference, subst_sub hρ, subst_C, ← h]

end

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
