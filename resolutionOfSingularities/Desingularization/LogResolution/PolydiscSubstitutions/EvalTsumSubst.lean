import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.PolydiscSubstitutions.EvalTsum
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation

theorem exists_evalTsum_subst_eq_of_forall_exists_evalTsum_eq {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n j : ℕ}
    (S : Fin (j + 1) → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (S l) = 0) (hSi : ∀ l, CoeffNormLeOne (S l))
    (hSs : ∀ z : Fin (j + 1) → Q, (∀ i, ‖z i‖ < 1) → ∃ a : Fin n ⊕ Fin 0 → Q, (∀ m, ‖a m‖ < 1) ∧ ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (S i) = z i)
    (φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) Q) (hφ : ∀ m, CoeffNormLeOne (φ m) ∧ constantCoeff (φ m) = 0)
    (hφX : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries (Fin (j + 1)) Q))
    (χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Q) (hχ : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin χ) (z : Fin (j + 1) → Q) (hz : ∀ i, ‖z i‖ < 1) :
    ∃ a : Fin n ⊕ Fin 1 → Q, (∀ m, ‖a m‖ < 1) ∧ ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (subst (fun l => (subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) (S l'))
      (φ l) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) (χ i) : MvPowerSeries (Fin n ⊕ Fin 1) Q) = z i := by
  classical
  obtain ⟨G, hG, -, hGχ⟩ := exists_inverse_of_isAutFixingOrigin hχ
  have hχb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (χ i) := fun i => ⟨1, (hχ.1.1 i).1⟩
  set y : Fin (j + 1) → Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum z (G l) with hy
  have hy1 : ∀ l, ‖y l‖ < 1 := by
    obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
    exact fun l => (Desingularization.LogResolution.DeckTransformations.ShiftedMonomials.norm_evalTsum_le_of_constantCoeff_eq_zero (hG l).2 (hG l).1 h0 h1.le hr).trans_lt h1
  have hyχ : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum y (χ i) = z i := fun i => by
    rw [hy, ← evalTsum_subst (fun m => (hG m).2) (fun m => (hG m).1) hz (hχb i), hGχ, Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation.evalTsum_X]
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
  have hE1 : ∀ s, CoeffNormLeOne (E s) := by
    rintro (s | s)
    · exact coeffNormLeOne_X _
    · exact s.elim0
  have hsE := hasSubst_of_constantCoeff_zero hE0
  set ψ : Option (Fin (j + 1)) → MvPowerSeries (Fin n ⊕ Fin 1) Q := fun o => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) fun l' => subst E (S l') with hψ
  have hψ0 : ∀ o, constantCoeff (ψ o) = 0 := by
    rintro (_ | l)
    · simp [hψ]
    · exact constantCoeff_subst_eq_zero hsE hE0 (hS0 l)
  have hψ1 : ∀ o, CoeffNormLeOne (ψ o) := by
    rintro (_ | l)
    · intro L; simp only [hψ, Option.elim_none, map_neg, norm_neg]; exact coeffNormLeOne_X _ L
    · exact fun L => Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le hE0 hE1 zero_le_one (hSi l) L
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  have hT0 : ∀ l, constantCoeff (subst ψ (φ l)) = 0 := fun l => constantCoeff_subst_eq_zero hsψ hψ0 (hφ l).2
  have hT1 : ∀ l, CoeffNormLeOne (subst ψ (φ l)) := fun l L =>
    Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le hψ0 hψ1 zero_le_one (hφ l).1 L
  have hc : ∀ o, Desingularization.NonarchimedeanAnalysis.evalTsum a (ψ o) = o.elim 0 y := by
    rintro (_ | l)
    · simp only [hψ, Option.elim_none]
      rw [Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation.evalTsum_neg, Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation.evalTsum_X, ha, Sum.elim_inr, neg_zero]
    · simp only [hψ, Option.elim_some]
      rw [evalTsum_subst hE0 hE1 ha1 ⟨1, hSi l⟩, ← ha0S l]
      congr 1
      funext s
      rcases s with s | s
      · simp only [hE, Sum.elim_inl]; rw [Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation.evalTsum_X, ha, Sum.elim_inl]
      · exact s.elim0
  have hT : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum a (subst ψ (φ l)) = y l := by
    intro l
    rw [evalTsum_subst hψ0 hψ1 ha1 ⟨1, (hφ l).1⟩, evalTsum_of_apply_none_eq_zero (by rw [hc]; rfl)]
    simp_rw [hφX, hc, Option.elim_some]
    exact Desingularization.LogResolution.ArtinSchreierFlows.SeriesEvaluation.evalTsum_X y l
  rw [evalTsum_subst hT0 hT1 ha1 (hχb i)]
  simp_rw [hT]
  exact hyχ i

end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
