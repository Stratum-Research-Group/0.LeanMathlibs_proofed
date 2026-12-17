import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ChangeOfVariablesBounds
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormMultiplicative
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis IsBounded supNorm)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def residueIndex (R : Fin n → Fin p) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (R m : ℕ)

def ringDegree (K : Fin n →₀ ℕ) : Fin n → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def quotientDegree (p : ℕ) (K : Fin n →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p

@[simp] lemma index_apply (R : Fin n → Fin p) (m : Fin n) : residueIndex R m = R m := by simp [residueIndex]
@[simp] lemma digitQuotient_apply (K : Fin n →₀ ℕ) (m : Fin n) : quotientDegree p K m = K m / p := by simp [quotientDegree]

lemma natCast_digit {k r : ℕ} (hr : r < p) :
    k % p = r ↔ r ≤ k ∧ p ∣ k - r := by
  constructor
  · intro h
    have := Nat.div_add_mod k p
    refine ⟨h ▸ Nat.mod_le k p, ⟨k / p, by omega⟩⟩
  · rintro ⟨h1, t, ht⟩
    have : k = p * t + r := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma digits_eq (K : Fin n →₀ ℕ) : p • quotientDegree p K + residueIndex (ringDegree (p := p) K) = K := by
  ext m; simp [ringDegree, Nat.div_add_mod]

lemma digitRemainder_digits (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : ringDegree (p := p) (p • I + residueIndex R) = R := by
  funext m; ext; simp [ringDegree, Nat.mod_eq_of_lt (R m).2]

lemma digitQuotient_digits (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : quotientDegree p (p • I + residueIndex R) = I := by
  ext m
  simp only [digitQuotient_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, index_apply]
  rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (R m).2, add_zero]

lemma monomial_eq_X_pow {Ω : Type u} [CommRing Ω] (R : Fin n → Fin p) :
    (∏ m, (X m : MvPowerSeries (Fin n) Ω) ^ (R m : ℕ)) = monomial (residueIndex R) 1 := by
  classical
  simp_rw [X_pow_eq]
  have : ∀ s : Finset (Fin n), ∏ m ∈ s, (monomial (Finsupp.single m (R m : ℕ)) (1 : Ω)) =
      monomial (∑ m ∈ s, Finsupp.single m (R m : ℕ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
  rw [this]
  congr 1
  rw [residueIndex, Finsupp.equivFunOnFinite_symm_eq_sum]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [CommRing Ω] [CharP Ω p]

lemma coeff_frobenius (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (g ^ p) = if ∀ m, p ∣ K m then (coeff (quotientDegree p K) g) ^ p else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← map_frobenius_expand p hp0, coeff_map]
  split_ifs with h
  · have hK : K = p • quotientDegree p K := by
      ext m; simp only [Finsupp.smul_apply, digitQuotient_apply, smul_eq_mul]; exact (Nat.mul_div_cancel' (h m)).symm
    rw [hK, coeff_expand_smul, ← hK, frobenius_def]
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_expand_of_not_dvd p hp0 g hm, map_zero]

lemma coeff_term (R : Fin n → Fin p) (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (monomial (residueIndex R) 1 * g ^ p) =
      if ringDegree (p := p) K = R then (coeff (quotientDegree p K) g) ^ p else 0 := by
  rw [coeff_monomial_mul]
  by_cases hK : ringDegree (p := p) K = R
  · have hle : residueIndex R ≤ K := fun m => by
      have := congrFun hK m; simp only [ringDegree, Fin.ext_iff] at this
      simp only [index_apply]; rw [← this]; exact Nat.mod_le _ _
    rw [if_pos hle, if_pos hK, one_mul, coeff_frobenius, if_pos]
    · rw [show quotientDegree p (K - residueIndex R) = quotientDegree p K from ?_]
      ext m
      have := congrFun hK m; simp only [ringDegree, Fin.ext_iff] at this
      simp only [digitQuotient_apply, Finsupp.tsub_apply, index_apply]
      rw [← this]
      have h2 := Nat.div_add_mod (K m) p
      rw [show K m - K m % p = p * (K m / p) by omega, Nat.mul_div_cancel_left _ hp.out.pos]
    · intro m
      have := congrFun hK m; simp only [ringDegree, Fin.ext_iff] at this
      simp only [Finsupp.tsub_apply, index_apply]
      exact ((natCast_digit (R m).2).mp this).2
  · rw [if_neg hK]
    split_ifs with hle
    · rw [one_mul, coeff_frobenius, if_neg]
      intro hdiv
      apply hK
      funext m; ext
      simp only [ringDegree]
      exact (natCast_digit (R m).2).mpr ⟨by simpa using hle m, by simpa using hdiv m⟩
    · rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def pthRoot [IsAlgClosed Ω] (w : Ω) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma primitiveRoot_pow [IsAlgClosed Ω] (w : Ω) : pthRoot (p := p) w ^ p = w :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma norm_primitiveRoot_le [IsAlgClosed Ω] (w : Ω) : ‖pthRoot (p := p) w‖ ≤ max 1 ‖w‖ := by
  by_contra h
  push Not at h
  have h1 : 1 < ‖pthRoot (p := p) w‖ := lt_of_le_of_lt (le_max_left _ _) h
  have : ‖pthRoot (p := p) w‖ ≤ ‖w‖ := by
    conv_rhs => rw [← primitiveRoot_pow (p := p) w]
    rw [norm_pow]
    exact le_self_pow₀ h1.le hp.out.ne_zero
  exact absurd (lt_of_le_of_lt (le_max_right _ _) h) (not_lt.mpr this)

noncomputable def partition [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω :=
  fun I => pthRoot (p := p) (coeff (p • I + residueIndex R) f)

lemma coeff_partialSum [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) (I : Fin n →₀ ℕ) :
    coeff I (partition f R) = pthRoot (p := p) (coeff (p • I + residueIndex R) f) := by
  rw [coeff_apply]; rfl

lemma coeff_sum_term (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (∑ R, monomial (residueIndex R) 1 * g R ^ p) = (coeff (quotientDegree p K) (g (ringDegree (p := p) K))) ^ p := by
  rw [map_sum]
  simp_rw [coeff_term]
  rw [Finset.sum_ite_eq]; simp

lemma eq_quotient_add_remainder [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ R : Fin n → Fin p, monomial (residueIndex R) 1 * partition f R ^ p := by
  ext K
  rw [coeff_sum_term, coeff_partialSum, primitiveRoot_pow (p := p), digits_eq]

lemma hasBoundedCoeffs_partialSum [IsAlgClosed Ω] {f : MvPowerSeries (Fin n) Ω} (hf : IsBounded f) (R : Fin n → Fin p) :
    IsBounded (partition f R) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max 1 C, fun I => by
    rw [coeff_partialSum]
    exact (norm_primitiveRoot_le _).trans (max_le_max le_rfl (hC _))⟩

lemma hasBoundedCoeffs_monomial (K : Fin n →₀ ℕ) : IsBounded (monomial K (1 : Ω)) := by
  classical
  exact ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sum_term (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, IsBounded (g R)) :
    IsBounded (∑ R, monomial (residueIndex R) 1 * g R ^ p) :=
  hasBoundedCoeffs_sum _ _ fun R _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hg R) p)

lemma sum_primitiveRoot_pow_eq_zero (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, IsBounded (g R))
    (J : Fin n → Fin p) : supNorm (g J) ^ p ≤ supNorm (∑ R, monomial (residueIndex R) 1 * g R ^ p) := by
  rw [← supNorm_pow (hg J)]
  refine supNorm_le (supNorm_nonneg _) fun L => ?_
  rw [coeff_frobenius]
  split_ifs
  · have := norm_coeff_le_supNorm (hasBoundedCoeffs_sum_term g hg) (p • quotientDegree p L + residueIndex J)
    rw [coeff_sum_term, digitRemainder_digits, digitQuotient_digits] at this
    exact this
  · simpa using supNorm_nonneg _

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
