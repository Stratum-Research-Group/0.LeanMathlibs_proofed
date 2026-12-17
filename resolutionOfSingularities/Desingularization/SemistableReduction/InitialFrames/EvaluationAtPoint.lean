import Desingularization.SemistableReduction.OrthonormalFrames.TotalDegreeTruncation
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.SemistableReduction.InitialFrames.VerticalFiberCoefficients
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.LinearRelationEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem evalAt_subst {j : ℕ} {w : Fin j → MvPowerSeries σ Q} (h0 : ∀ i, constantCoeff (w i) = 0)
    (h1 : ∀ i, CoeffsNormLeOne (w i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (w i)) f := by
  letI : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  exact Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials.evalAt_subst h0 h1 hb hf

theorem norm_evalAt_lt_one {w : MvPowerSeries σ Q} (h0 : constantCoeff w = 0) (h1 : CoeffsNormLeOne w) {b : σ → Q}
    (hb : ∀ m, ‖b m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b w‖ < 1 := by
  letI : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨ρ, r0, r1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  exact (Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials.norm_evalAt_le_of_constantCoeff_eq_zero h0 h1 r0 r1.le hr).trans_lt r1
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ} (hj : j ≤ n)

theorem evalAt_extendVars {b : Fin n → Q} (hb : ∀ m, ‖b m‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => b (Fin.castLE hj m)) f := by
  unfold extendVars
  rw [evalAt_subst (fun m => constantCoeff_X _) (fun m I => ?_) hb hf]
  · simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · rw [coeff_X]; split_ifs <;> simp

theorem map_extendVars {R : Type u} [NormedField R] (i : Q →+* R) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map i (extendVars hj f) = extendVars hj (map i f) := by
  unfold extendVars
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1; funext m; exact map_X _ _

theorem eq_extendVars_fiberCoeff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) :
    f = extendVars hj (frameCoeff hj f 0) := by
  ext K
  rw [Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity.coeff_extendVars]
  split_ifs with hK
  · rw [Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.coeff_fiberCoeff]
    congr 1
    have h0 : Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.verticalExponent (j := j) K = 0 := by
      ext v
      rw [Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.verticalExponent_apply]
      by_contra hne
      have := hK v.1 (Finsupp.mem_support_iff.2 hne)
      have := v.2
      simp only [Finsupp.coe_zero, Pi.zero_apply] at *
      omega
    rw [← h0, Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.combinedExponent_restrictBase_verticalExponent]
  · by_contra hne
    apply hK
    intro m hm
    exact hf K hne m hm
end

lemma evalAt_zero {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_apply_eq {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (a : P) : ‖g a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := hG a ha
  apply le_antisymm
  · calc ‖g a‖ = ‖(g a - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ max ‖g a - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖a‖ := max_eq_right h1.le
  · by_contra hlt; push Not at hlt
    have : ‖a‖ ≤ max ‖a - g a‖ ‖g a‖ := by
      calc ‖a‖ = ‖(a - g a) + g a‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h <;> linarith
end

end Desingularization.SemistableReduction.AffinoidFrames.LinearRelationEvaluation
