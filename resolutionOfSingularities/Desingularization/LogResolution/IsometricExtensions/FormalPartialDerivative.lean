import Desingularization.LogResolution.IsometricExtensions.VariableSubsetPowExpansion
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

section
variable {σ : Type} {R : Type u} [NormedField R]

lemma formalPartialDeriv_eq_pderiv (b : σ) (f : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f = MvPowerSeries.pderiv (R := R) b f := by
  ext n
  rw [coeff_formalPartialDeriv, coeff_pderiv]
  push_cast; ring

lemma formalPartialDeriv_add (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f + g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f + Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [formalPartialDeriv_eq_pderiv, map_add]

lemma formalPartialDeriv_mul (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f * g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f * g + f * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul]; ring

lemma formalPartialDeriv_one (b : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (1 : MvPowerSeries σ R) = 0 := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_one]

lemma formalPartialDeriv_X [DecidableEq σ] (b l : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X l : MvPowerSeries σ R) = if l = b then 1 else 0 := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

lemma coeff_single_one_mul (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      coeff (Finsupp.single b 1) f * constantCoeff g + constantCoeff f * coeff (Finsupp.single b 1) g := by
  rw [← constantCoeff_formalPartialDeriv, formalPartialDeriv_mul, map_add, map_mul, map_mul, constantCoeff_formalPartialDeriv, constantCoeff_formalPartialDeriv]

lemma coeff_single_one_pow_char_eq_zero (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (g ^ p) = 0 := by
  have := coeff_pow_expChar_pow_eq_zero_of_not_dvd p g 1 (K := Finsupp.single b 1) (i := b)
    (by rw [pow_one, Finsupp.single_eq_same]; exact Nat.Prime.not_dvd_one (Fact.out))
  rwa [pow_one] at this

lemma formalPartialDeriv_pow_char (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (g ^ p) = 0 := by
  ext I
  rw [coeff_formalPartialDeriv, map_zero]
  by_cases h : p ∣ I b + 1
  · rw [(CharP.cast_eq_zero_iff R p _).2 h, zero_mul]
  · have := coeff_pow_expChar_pow_eq_zero_of_not_dvd p g 1 (K := I + Finsupp.single b 1) (i := b)
      (by rw [pow_one, Finsupp.add_apply, Finsupp.single_eq_same]; exact h)
    rw [pow_one] at this
    rw [this, mul_zero]

end

end Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem
