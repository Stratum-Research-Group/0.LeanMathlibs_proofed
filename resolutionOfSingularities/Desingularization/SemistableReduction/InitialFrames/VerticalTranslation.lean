import Desingularization.SemistableReduction.InitialFrames.ScaledSeries
import Desingularization.SemistableReduction.LevelSubgroups.EvaluationRingHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def translateVertical (j : ℕ) (x : Fin n → Q) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q :=
  fun m => C (x m) + if j ≤ (m : ℕ) then X m else 0

lemma admissible_translateVertical (j : ℕ) {x : Fin n → Q} {ρ : ℝ} (hρ1 : ρ ≤ 1) (hx : ∀ m, ‖x m‖ ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (translateVertical j x) := by
  classical
  intro m
  refine ⟨fun I => ?_, ?_⟩
  · simp only [translateVertical, map_add, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1; simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X, add_zero]
      exact (hx m).trans hρ1
    · subst h1; simp
      exact (hx m).trans hρ1
    · rw [zero_add, coeff_X]; split_ifs <;> simp
    · simp
  · simp only [translateVertical, map_add, constantCoeff_C]
    split_ifs <;> simp [hx m]

variable [CompleteSpace Q]

lemma evalAt_translateVertical {x z : Fin n → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (j : ℕ) (m : Fin n) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (translateVertical j x m) = x m + if j ≤ (m : ℕ) then z m else 0 := by
  classical
  simp only [translateVertical]
  split_ifs
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · rw [add_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, add_zero]

lemma constantCoeff_comp_translateVertical (j : ℕ) {x : Fin n → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) F) = Desingularization.NonarchimedeanAnalysis.evalTsum x F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  rw [← Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries.evalAt_zero_eq_constantCoeff,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1 (fun m => by simpa using hρ0) hF]
  congr 1; funext m
  rw [evalAt_translateVertical (fun m => by simp)]; simp

lemma evalAt_comp_translateVertical (j : ℕ) {x z : Fin n → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q}
    (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => x m + if j ≤ (m : ℕ) then z m else 0) F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (σ := Fin n ⊕ Fin n) (a := Sum.elim x z)
    (fun s => by rcases s with m | m; exacts [hx m, hz m])
  have hx' : ∀ m, ‖x m‖ ≤ ρ := fun m => hρ (Sum.inl m)
  have hz' : ∀ m, ‖z m‖ ≤ ρ := fun m => hρ (Sum.inr m)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (admissible_translateVertical j hρ1.le hx') hρ0 hρ1 hz' hF]
  congr 1; funext m; rw [evalAt_translateVertical hz]

lemma norm_coeff_comp_translateVertical_le (j : ℕ) {x : Fin n → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (I : Fin n →₀ ℕ) :
    ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1.le hF) I).trans
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (admissible_translateVertical j hρ1.le hρ) hρ0 hρ1.le hF)

lemma comp_translateVertical_eq_C_of_onlyIn (j : ℕ) (x : Fin n → Q) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q}
    (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateVertical j x) F = C (Desingularization.NonarchimedeanAnalysis.evalTsum x F) := by
  classical
  have hmono : ∀ I : Fin n →₀ ℕ, coeff I F ≠ 0 → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (translateVertical j x) I = C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
    intro I hI
    unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm' : (m : ℕ) < j := hF I hI m hm
    simp only [translateVertical, if_neg (by omega : ¬ j ≤ (m : ℕ)), add_zero, map_pow]
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, coeff_C]
  have hterm : ∀ I, coeff I F * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (translateVertical j x) I) =
      if J = 0 then coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I else 0 := by
    intro I
    by_cases hI : coeff I F = 0
    · simp [hI]
    · rw [hmono I hI, coeff_C]; split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with hJ
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  · simp

end

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
