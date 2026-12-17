import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CompleteValuedFields.BoundedSeriesFractionField
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma mvPolynomial_coeff_expand_of_not_dvd (t : MvPolynomial (Fin j) P) (K : Fin j →₀ ℕ)
    (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) : (MvPolynomial.expand p t).coeff K = 0 := by
  classical
  induction t using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.coeff_monomial, if_neg (Ne.symm (hK d))]
  | add a b ha hb => rw [map_add, MvPolynomial.coeff_add_apply, ha, hb, add_zero]

lemma mvPolynomial_coeff_pow_smul (t : MvPolynomial (Fin j) P) (L : Fin j →₀ ℕ) :
    (t ^ p).coeff (p • L) = t.coeff L ^ p := by
  have : ExpChar P p := ExpChar.prime (Fact.out)
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    MvPolynomial.coeff_expand_smul p (Fact.out : p.Prime).ne_zero, frobenius_def]

lemma mvPolynomial_coeff_pow_of_not_dvd (t : MvPolynomial (Fin j) P) (K : Fin j →₀ ℕ)
    (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) : (t ^ p).coeff K = 0 := by
  have : ExpChar P p := ExpChar.prime (Fact.out)
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    mvPolynomial_coeff_expand_of_not_dvd t K hK, map_zero]

lemma coeff_pow_truncBox (g : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) (N : ℕ) (hN : K.degree ≤ N) :
    coeff K (g ^ p) = coeff K (((truncBox N g : MvPolynomial (Fin j) P) : Polydisc.PolydiscSeries j P) ^ p) := by
  have hp := (Fact.out : p.Prime)
  have : CharP (Polydisc.PolydiscSeries j P) p := charP_of_injective_algebraMap (fun a b h => by
    have := congrArg constantCoeff h
    rwa [algebraMap_mvPowerSeries_eq_C, algebraMap_mvPowerSeries_eq_C, constantCoeff_C, constantCoeff_C] at this) p
  have : g = ((truncBox N g : MvPolynomial (Fin j) P) : Polydisc.PolydiscSeries j P) + (g - truncBox N g) := by ring
  conv_lhs => rw [this]
  rw [add_pow_char, map_add]
  have hs : HasOrderAtLeast (N + 1) ((g - truncBox N g : Polydisc.PolydiscSeries j P) ^ p) :=
    fun J hJ => (hasOrderAtLeast_sub_truncBox N g).pow p J (by nlinarith [hp.one_lt])
  rw [hs K (by omega), add_zero]

lemma coeff_pow_smul (g : Polydisc.PolydiscSeries j P) (L : Fin j →₀ ℕ) :
    coeff (p • L) (g ^ p) = coeff L g ^ p := by
  rw [coeff_pow_truncBox g (p • L) (p • L).degree le_rfl, ← MvPolynomial.coe_pow,
    MvPolynomial.coeff_coe, mvPolynomial_coeff_pow_smul, ← MvPolynomial.coeff_coe (truncBox _ g), coeff_truncBox,
    if_pos]
  apply le_boxExponent_of_degree_le
  rw [map_nsmul, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos

lemma coeff_pow_of_not_dvd (g : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) :
    coeff K (g ^ p) = 0 := by
  rw [coeff_pow_truncBox g K K.degree le_rfl, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe,
    mvPolynomial_coeff_pow_of_not_dvd _ K hK]

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
