import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.VariableDependence
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism

section
variable {σ : Type} {R : Type u} [NormedField R]

lemma partialDeriv_eq_pderiv (b : σ) (f : MvPowerSeries σ R) : pairing b f = MvPowerSeries.pderiv (R := R) b f := by
  ext n
  rw [coeff_partialDeriv, MvPowerSeries.coeff_pderiv]
  push_cast; ring

lemma partialDeriv_add (b : σ) (f g : MvPowerSeries σ R) : pairing b (f + g) = pairing b f + pairing b g := by
  simp only [partialDeriv_eq_pderiv, map_add]

lemma partialDeriv_mul (b : σ) (f g : MvPowerSeries σ R) : pairing b (f * g) = pairing b f * g + f * pairing b g := by
  simp only [partialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul]; ring

lemma partialDeriv_one (b : σ) : pairing b (1 : MvPowerSeries σ R) = 0 := by
  rw [partialDeriv_eq_pderiv, pderiv_one]

lemma partialDeriv_X [DecidableEq σ] (b l : σ) : pairing b (X l : MvPowerSeries σ R) = if l = b then 1 else 0 := by
  rw [partialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

lemma coeff_one_mul (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      coeff (Finsupp.single b 1) f * constantCoeff g + constantCoeff f * coeff (Finsupp.single b 1) g := by
  rw [← constantCoeff_partialDeriv, partialDeriv_mul, map_add, map_mul, map_mul, constantCoeff_partialDeriv, constantCoeff_partialDeriv]

lemma coeff_one_pow_prime (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (g ^ p) = 0 := by
  have := coeff_pow_prime_pow_eq_zero p g 1 (K := Finsupp.single b 1) (i := b)
    (by rw [pow_one, Finsupp.single_eq_same]; exact Nat.Prime.not_dvd_one (Fact.out))
  rwa [pow_one] at this

lemma partialDeriv_pow_prime (p : ℕ) [CharP R p] [Fact p.Prime] (b : σ) (g : MvPowerSeries σ R) :
    pairing b (g ^ p) = 0 := by
  ext I
  rw [coeff_partialDeriv, map_zero]
  by_cases h : p ∣ I b + 1
  · rw [(CharP.cast_eq_zero_iff R p _).2 h, zero_mul]
  · have := coeff_pow_prime_pow_eq_zero p g 1 (K := I + Finsupp.single b 1) (i := b)
      (by rw [pow_one, Finsupp.add_apply, Finsupp.single_eq_same]; exact h)
    rw [pow_one] at this; rw [this, mul_zero]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism
