import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberTransport
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

def IsAutomorphismInvariant : Prop :=
  ∀ (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (τ : Fin j → series j Q), IsAutomorphism τ → (∀ m, constantCoeff (τ m) = 0) →
    ∃ σ : Fin j → series j Q, IsAutomorphism σ ∧ (∀ m, constantCoeff (σ m) = 0) ∧
      (∀ m, comparison σ (τ m) = X m) ∧ ∀ m, comparison τ (σ m) = X m

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma monomial_evalAt_zero (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  have hm' : I m ≠ 0 := by simpa using hm
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm') (by simp [zero_pow hm'])

lemma evalAt_zero (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by rw [monomial_evalAt_zero I hI, mul_zero]), monomial_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma isAdmissible_of_isAutomorphism {τ : Fin j → series j P} (hτ : IsAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : IsAdmissible ρ τ := fun m => ⟨(hτ.1 m).1, by rw [h0 m, norm_zero]; exact hρ⟩

lemma isBounded_of_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, hf⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma constantCoeff_comp_of_constantCoeff_eq_zero {τ : Fin j → series j P} (hτ : IsAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0)
    {f : series j P} (hf : IsBounded f) : constantCoeff (comparison τ f) = constantCoeff f := by
  have h := evalAt_comp (isAdmissible_of_isAutomorphism hτ h0 le_rfl) le_rfl zero_lt_one (a := 0) (fun m => by simp) hf
  rw [evalAt_zero] at h
  rw [h]
  have hz : (fun m => evalAt (0 : Fin j → P) (τ m)) = 0 := by
    funext m
    rw [evalAt_zero, h0 m]
    rfl
  rw [hz, evalAt_zero]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
