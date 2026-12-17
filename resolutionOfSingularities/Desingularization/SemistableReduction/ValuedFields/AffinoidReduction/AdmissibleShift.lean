import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ScalingPartialDerivatives
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.EvaluationHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {n : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def restrictedSubring (j : ℕ) (x : Fin n → Q) : Fin n → series n Q :=
  fun m => C (x m) + if j ≤ (m : ℕ) then X m else 0

lemma isAdmissible_shift (j : ℕ) {x : Fin n → Q} {ρ : ℝ} (hρ1 : ρ ≤ 1) (hx : ∀ m, ‖x m‖ ≤ ρ) :
    IsAdmissible ρ (restrictedSubring j x) := by
  classical
  intro m
  refine ⟨fun I => ?_, ?_⟩
  · simp only [restrictedSubring, map_add, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1; simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X, add_zero]
      exact (hx m).trans hρ1
    · subst h1; simp
      exact (hx m).trans hρ1
    · rw [zero_add, coeff_X]; split_ifs <;> simp
    · simp
  · simp only [restrictedSubring, map_add, constantCoeff_C]
    split_ifs <;> simp [hx m]

variable [CompleteSpace Q]

lemma evalAt_shift {x z : Fin n → Q} (hz : IsInDomain z) (j : ℕ) (m : Fin n) :
    evalAt z (restrictedSubring j x m) = x m + if j ≤ (m : ℕ) then z m else 0 := by
  classical
  simp only [restrictedSubring]
  split_ifs
  · rw [eval_add hz (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, eval_X]
  · rw [add_zero, eval_C, add_zero]

lemma constantCoeff_comp_shift (j : ℕ) {x : Fin n → Q} (hx : IsInDomain x) {F : series n Q} (hF : IsBounded F) :
    constantCoeff (comparison (restrictedSubring j x) F) = evalAt x F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hx
  rw [← Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.evalAt_zero_eq_constantCoeff,
    evalAt_comp (isAdmissible_shift j hρ1.le hρ) hρ0 hρ1 (fun m => by simpa using hρ0) hF]
  congr 1; funext m
  rw [evalAt_shift (fun m => by simp)]; simp

lemma evalAt_comp_shift (j : ℕ) {x z : Fin n → Q} (hx : IsInDomain x) (hz : IsInDomain z) {F : series n Q} (hF : IsBounded F) :
    evalAt z (comparison (restrictedSubring j x) F) = evalAt (fun m => x m + if j ≤ (m : ℕ) then z m else 0) F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius (σ := Fin n ⊕ Fin n) (a := Sum.elim x z)
    (fun s => by rcases s with m | m; exacts [hx m, hz m])
  have hx' : ∀ m, ‖x m‖ ≤ ρ := fun m => hρ (Sum.inl m)
  have hz' : ∀ m, ‖z m‖ ≤ ρ := fun m => hρ (Sum.inr m)
  rw [evalAt_comp (isAdmissible_shift j hρ1.le hx') hρ0 hρ1 hz' hF]
  congr 1; funext m; rw [evalAt_shift hz]

lemma coeff_comp_shift_le (j : ℕ) {x : Fin n → Q} (hx : IsInDomain x) {F : series n Q} (hF : IsBounded F) (I : Fin n →₀ ℕ) :
    ‖coeff I (comparison (restrictedSubring j x) F)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hx
  exact (norm_coeff_le_supNorm (hasBoundedCoeffs_comp (isAdmissible_shift j hρ1.le hρ) hρ0 hρ1.le hF) I).trans
    (supNorm_comp_le (isAdmissible_shift j hρ1.le hρ) hρ0 hρ1.le hF)

lemma comp_shift_dependsOnly (j : ℕ) (x : Fin n → Q) {F : series n Q}
    (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) : comparison (restrictedSubring j x) F = C (evalAt x F) := by
  classical
  have hmono : ∀ I : Fin n →₀ ℕ, coeff I F ≠ 0 → monomialSet (restrictedSubring j x) I = C (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I) := by
    intro I hI
    unfold monomialSet Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm' : (m : ℕ) < j := hF I hI m hm
    simp only [restrictedSubring, if_neg (by omega : ¬ j ≤ (m : ℕ)), add_zero, map_pow]
  ext J
  rw [coeff_comp, coeff_C]
  have hterm : ∀ I, coeff I F * coeff J (monomialSet (restrictedSubring j x) I) =
      if J = 0 then coeff I F * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial x I else 0 := by
    intro I
    by_cases hI : coeff I F = 0
    · simp [hI]
    · rw [hmono I hI, coeff_C]; split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hJ
  · rw [eval_eq_tsum]
  · simp

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
