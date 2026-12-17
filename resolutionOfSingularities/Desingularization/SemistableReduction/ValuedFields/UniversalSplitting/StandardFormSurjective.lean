import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PointEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EvaluationAtPoint

theorem standardForm_surjective {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ}
    (S : Fin (j + 1) → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (S l) = 0) (hSi : ∀ l, IntegralityCondition (S l))
    (hSs : ∀ z : Fin (j + 1) → Q, (∀ i, ‖z i‖ < 1) → ∃ a : Fin n ⊕ Fin 0 → Q, (∀ m, ‖a m‖ < 1) ∧ ∀ i, evalAt a (S i) = z i)
    (φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) Q) (hφ : ∀ m, IntegralityCondition (φ m) ∧ constantCoeff (φ m) = 0)
    (hφX : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries (Fin (j + 1)) Q))
    (χ : Fin (j + 1) → GlobalFrames.series (j + 1) Q) (hχ : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent χ) (z : Fin (j + 1) → Q) (hz : ∀ i, ‖z i‖ < 1) :
    ∃ a : Fin n ⊕ Fin 1 → Q, (∀ m, ‖a m‖ < 1) ∧ ∀ i, evalAt a (subst (fun l => (subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) (S l'))
      (φ l) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) (χ i) : MvPowerSeries (Fin n ⊕ Fin 1) Q) = z i := by
  classical
  obtain ⟨G, hG, -, hGχ⟩ := automorphism_leftInverse hχ
  have hχb : ∀ i, IsBounded (χ i) := fun i => ⟨1, (hχ.1.1 i).1⟩
  set y : Fin (j + 1) → Q := fun l => evalAt z (G l) with hy
  have hy1 : ∀ l, ‖y l‖ < 1 := by
    obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hz
    exact fun l => (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation.norm_evalAt_le_of_const (hG l).2 (hG l).1 h0 h1.le hr).trans_lt h1
  have hyχ : ∀ i, evalAt y (χ i) = z i := fun i => by
    rw [hy, ← evalAt_subst (fun m => (hG m).2) (fun m => (hG m).1) hz (hχb i), hGχ, evalAt_X]
  obtain ⟨a0, ha0, ha0S⟩ := hSs y hy1
  set a : Fin n ⊕ Fin 1 → Q := Sum.elim (fun m => a0 (.inl m)) (fun _ => 0) with ha
  have ha1 : ∀ m, ‖a m‖ < 1 := by
    rintro (m | m)
    · exact ha0 (.inl m)
    · simp [ha]
  refine ⟨a, ha1, fun i => ?_⟩
  set E : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
    Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0 with hE
  have hE0 : ∀ s, constantCoeff (E s) = 0 := by
    rintro (s | s)
    · simp [hE]
    · exact s.elim0
  have hE1 : ∀ s, IntegralityCondition (E s) := by
    rintro (s | s)
    · exact isIntegral_X _
    · exact s.elim0
  have hsE := hasSubst_of_constantCoeff_zero hE0
  set ψ : Option (Fin (j + 1)) → MvPowerSeries (Fin n ⊕ Fin 1) Q := fun o => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) fun l' => subst E (S l') with hψ
  have hψ0 : ∀ o, constantCoeff (ψ o) = 0 := by
    rintro (_ | l)
    · simp [hψ]
    · exact constantCoeff_subst_eq_zero hsE hE0 (hS0 l)
  have hψ1 : ∀ o, IntegralityCondition (ψ o) := by
    rintro (_ | l)
    · intro L; simp only [hψ, Option.elim_none, map_neg, norm_neg]; exact isIntegral_X _ L
    · exact fun L => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le hE0 hE1 zero_le_one (hSi l) L
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  have hT0 : ∀ l, constantCoeff (subst ψ (φ l)) = 0 := fun l => constantCoeff_subst_eq_zero hsψ hψ0 (hφ l).2
  have hT1 : ∀ l, IntegralityCondition (subst ψ (φ l)) := fun l L =>
    Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le hψ0 hψ1 zero_le_one (hφ l).1 L
  have hc : ∀ o, evalAt a (ψ o) = o.elim 0 y := by
    rintro (_ | l)
    · simp only [hψ, Option.elim_none]
      rw [evalAt_neg, evalAt_X, ha, Sum.elim_inr, neg_zero]
    · simp only [hψ, Option.elim_some]
      rw [evalAt_subst hE0 hE1 ha1 ⟨1, hSi l⟩, ← ha0S l]
      congr 1
      funext s
      rcases s with s | s
      · simp only [hE, Sum.elim_inl]; rw [evalAt_X, ha, Sum.elim_inl]
      · exact s.elim0
  have hT : ∀ l, evalAt a (subst ψ (φ l)) = y l := by
    intro l
    rw [evalAt_subst hψ0 hψ1 ha1 ⟨1, (hφ l).1⟩, evalAt_none_eq_zero (by rw [hc]; rfl)]
    simp_rw [hφX, hc, Option.elim_some]
    exact evalAt_X y l
  rw [evalAt_subst hT0 hT1 ha1 (hχb i)]
  simp_rw [hT]
  exact hyχ i

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
