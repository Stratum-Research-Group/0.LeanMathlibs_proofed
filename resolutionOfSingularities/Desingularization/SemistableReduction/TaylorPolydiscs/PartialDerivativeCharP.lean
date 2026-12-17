import Desingularization.SemistableReduction.TaylorPolydiscs.FrobeniusPowerDependence
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

section
variable {σ : Type} {R : Type u} [NormedField R]

lemma partialDeriv_eq_pderiv (b : σ) (f : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f = MvPowerSeries.pderiv (R := R) b f := by
  ext n
  rw [coeff_pd, coeff_pderiv]
  push_cast; ring

lemma partialDeriv_add (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f + g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f + Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [partialDeriv_eq_pderiv, map_add]

lemma partialDeriv_mul (b : σ) (f g : MvPowerSeries σ R) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f * g) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f * g + f * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g := by
  simp only [partialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul]; ring

lemma partialDeriv_one (b : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (1 : MvPowerSeries σ R) = 0 := by
  rw [partialDeriv_eq_pderiv, pderiv_one]

lemma partialDeriv_X [DecidableEq σ] (b l : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X l : MvPowerSeries σ R) = if l = b then 1 else 0 := by
  rw [partialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

lemma coeff_single_one_mul (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      coeff (Finsupp.single b 1) f * constantCoeff g + constantCoeff f * coeff (Finsupp.single b 1) g := by
  rw [← constantCoeff_pd, partialDeriv_mul, map_add, map_mul, map_mul, constantCoeff_pd, constantCoeff_pd]

lemma coeff_single_one_pow_char_eq_zero (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (g ^ p) = 0 := by
  have := coeff_pow_expChar_pow_eq_zero p g 1 (K := Finsupp.single b 1) (i := b)
    (by rw [pow_one, Finsupp.single_eq_same]; exact Nat.Prime.not_dvd_one (Fact.out))
  rwa [pow_one] at this

lemma partialDeriv_pow_char_eq_zero (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (g ^ p) = 0 := by
  ext I
  rw [coeff_pd, map_zero]
  by_cases h : p ∣ I b + 1
  · rw [(CharP.cast_eq_zero_iff R p _).2 h, zero_mul]
  · have := coeff_pow_expChar_pow_eq_zero p g 1 (K := I + Finsupp.single b 1) (i := b)
      (by rw [pow_one, Finsupp.add_apply, Finsupp.single_eq_same]; exact h)
    rw [pow_one] at this
    rw [this, mul_zero]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity
