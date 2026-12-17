import Desingularization.LogResolution.IsometricExtensions.IntegralPointLifting
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def ExistsInverseOfIsAutFixingZero : Prop :=
  ∀ (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ → (∀ m, constantCoeff (τ m) = 0) →
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ m, constantCoeff (σ m) = 0) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma monomialEval_zero (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
    (by simp [zero_pow (show I m ≠ 0 by simpa using hm)])

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero I hI, mul_zero]), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma isAdmissibleSubst_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [h0 m, norm_zero]; exact hρ⟩

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma constantCoeff_comp_of_constantCoeff_eq_zero {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = constantCoeff f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (isAdmissibleSubst_of_isPolydiscAutomorphism hτ h0 le_rfl) le_rfl zero_lt_one (a := 0) (fun m => by simp) hf
  rw [evalTsum_zero] at h
  rw [h]
  have hz : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (τ m)) = 0 := by
    funext m
    rw [evalTsum_zero, h0 m]
    rfl
  rw [hz, evalTsum_zero]

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
