import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TruncationEvaluation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CoefficientMapCombination
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem eval_succ {j : ℕ} {w : Fin j → MvPowerSeries σ Q} (h0 : ∀ i, constantCoeff (w i) = 0)
    (h1 : ∀ i, IntegralityCondition (w i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {f : series j Q} (hf : IsBounded f) :
    evalAt b (subst w f) = evalAt (fun i => evalAt b (w i)) f := by
  letI : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation.evalAt_subst h0 h1 hb hf

theorem eval_lt {w : MvPowerSeries σ Q} (h0 : constantCoeff w = 0) (h1 : IntegralityCondition w) {b : σ → Q}
    (hb : ∀ m, ‖b m‖ < 1) : ‖evalAt b w‖ < 1 := by
  letI : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨ρ, r0, r1, hr⟩ := exists_radius hb
  exact (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation.norm_evalAt_le_of_const h0 h1 r0 r1.le hr).trans_lt r1
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ} (hj : j ≤ n)

theorem eval_lift {b : Fin n → Q} (hb : ∀ m, ‖b m‖ < 1) {f : series j Q} (hf : IsBounded f) :
    evalAt b (chartLift hj f) = evalAt (fun m => b (Fin.castLE hj m)) f := by
  unfold chartLift
  rw [eval_succ (fun m => constantCoeff_X _) (fun m I => ?_) hb hf]
  · simp only [eval_X]
  · rw [coeff_X]; split_ifs <;> simp

theorem map_lift {R : Type u} [NormedField R] (i : Q →+* R) (f : series j Q) :
    map i (chartLift hj f) = chartLift hj (map i f) := by
  unfold chartLift
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1; funext m; exact map_X _ _

theorem lift_coeff {f : series n Q} (hf : SupportedIn {m : Fin n | (m : ℕ) < j} f) :
    f = chartLift hj (coordinateValuation hj f 0) := by
  ext K
  rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange.coeff_shift]
  split_ifs with hK
  · rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion.coeff_coeffMap]
    congr 1
    have h0 : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion.highestIndex (j := j) K = 0 := by
      ext v
      rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion.highPart_apply]
      by_contra hne
      have := hK v.1 (Finsupp.mem_support_iff.2 hne)
      have := v.2
      simp only [Finsupp.coe_zero, Pi.zero_apply] at *
      omega
    rw [← h0, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion.combine_residue_highPart]
  · by_contra hne
    apply hK
    intro m hm
    exact hf K hne m hm
end

lemma eval_zero {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    evalAt (0 : σ → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : σ → P) I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma tsub_le (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_generator {g : P ≃ₐ[k] P} (hG : MemValueGroup g) (a : P) : ‖g a‖ = ‖a‖ := by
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

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift
