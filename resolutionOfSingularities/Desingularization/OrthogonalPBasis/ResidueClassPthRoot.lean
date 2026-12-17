import Desingularization.OrthogonalPBasis.PthPowerCombination
import Desingularization.CompleteValuedFields.SupNormMul
open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def finsuppOfResidues (R : Fin n → Fin p) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (R m : ℕ)

def multiIndexMod (K : Fin n →₀ ℕ) : Fin n → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def multiIndexDiv (p : ℕ) (K : Fin n →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p

@[simp] lemma finsuppOfResidues_apply (R : Fin n → Fin p) (m : Fin n) : finsuppOfResidues R m = R m := by simp [finsuppOfResidues]
@[simp] lemma multiIndexDiv_apply (K : Fin n →₀ ℕ) (m : Fin n) : multiIndexDiv p K m = K m / p := by simp [multiIndexDiv]

lemma mod_eq_iff_le_and_dvd_sub {k r : ℕ} (hr : r < p) :
    k % p = r ↔ r ≤ k ∧ p ∣ k - r := by
  constructor
  · intro h
    have := Nat.div_add_mod k p
    refine ⟨h ▸ Nat.mod_le k p, ⟨k / p, by omega⟩⟩
  · rintro ⟨h1, t, ht⟩
    have : k = p * t + r := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma smul_multiIndexDiv_add_multiIndexMod (K : Fin n →₀ ℕ) : p • multiIndexDiv p K + finsuppOfResidues (multiIndexMod (p := p) K) = K := by
  ext m; simp [multiIndexMod, Nat.div_add_mod]

lemma multiIndexMod_smul_add (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : multiIndexMod (p := p) (p • I + finsuppOfResidues R) = R := by
  funext m; ext; simp [multiIndexMod, Nat.mod_eq_of_lt (R m).2]

lemma multiIndexDiv_smul_add (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : multiIndexDiv p (p • I + finsuppOfResidues R) = I := by
  ext m
  simp only [multiIndexDiv_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppOfResidues_apply]
  rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (R m).2, add_zero]

lemma prod_X_pow_eq_monomial {Ω : Type u} [CommRing Ω] (R : Fin n → Fin p) :
    (∏ m, (X m : MvPowerSeries (Fin n) Ω) ^ (R m : ℕ)) = monomial (finsuppOfResidues R) 1 := by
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
  rw [finsuppOfResidues, Finsupp.equivFunOnFinite_symm_eq_sum]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [CommRing Ω] [CharP Ω p]

lemma coeff_pow_char (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (g ^ p) = if ∀ m, p ∣ K m then (coeff (multiIndexDiv p K) g) ^ p else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← map_frobenius_expand p hp0, coeff_map]
  split_ifs with h
  · have hK : K = p • multiIndexDiv p K := by
      ext m; simp only [Finsupp.smul_apply, multiIndexDiv_apply, smul_eq_mul]; exact (Nat.mul_div_cancel' (h m)).symm
    rw [hK, coeff_expand_smul, ← hK, frobenius_def]
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_expand_of_not_dvd p hp0 g hm, map_zero]

lemma coeff_monomial_mul_pow (R : Fin n → Fin p) (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (monomial (finsuppOfResidues R) 1 * g ^ p) =
      if multiIndexMod (p := p) K = R then (coeff (multiIndexDiv p K) g) ^ p else 0 := by
  rw [coeff_monomial_mul]
  by_cases hK : multiIndexMod (p := p) K = R
  · have hle : finsuppOfResidues R ≤ K := fun m => by
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [finsuppOfResidues_apply]; rw [← this]; exact Nat.mod_le _ _
    rw [if_pos hle, if_pos hK, one_mul, coeff_pow_char, if_pos]
    · rw [show multiIndexDiv p (K - finsuppOfResidues R) = multiIndexDiv p K from ?_]
      ext m
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [multiIndexDiv_apply, Finsupp.tsub_apply, finsuppOfResidues_apply]
      rw [← this]
      have h2 := Nat.div_add_mod (K m) p
      rw [show K m - K m % p = p * (K m / p) by omega, Nat.mul_div_cancel_left _ hp.out.pos]
    · intro m
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [Finsupp.tsub_apply, finsuppOfResidues_apply]
      exact ((mod_eq_iff_le_and_dvd_sub (R m).2).mp this).2
  · rw [if_neg hK]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char, if_neg]
      intro hdiv
      apply hK
      funext m; ext
      simp only [multiIndexMod]
      exact (mod_eq_iff_le_and_dvd_sub (R m).2).mpr ⟨by simpa using hle m, by simpa using hdiv m⟩
    · rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def pthRoot [IsAlgClosed Ω] (w : Ω) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma pthRoot_pow [IsAlgClosed Ω] (w : Ω) : pthRoot (p := p) w ^ p = w :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma norm_pthRoot_le [IsAlgClosed Ω] (w : Ω) : ‖pthRoot (p := p) w‖ ≤ max 1 ‖w‖ := by
  by_contra h
  push Not at h
  have h1 : 1 < ‖pthRoot (p := p) w‖ := lt_of_le_of_lt (le_max_left _ _) h
  have : ‖pthRoot (p := p) w‖ ≤ ‖w‖ := by
    conv_rhs => rw [← pthRoot_pow (p := p) w]
    rw [norm_pow]
    exact le_self_pow₀ h1.le hp.out.ne_zero
  exact absurd (lt_of_le_of_lt (le_max_right _ _) h) (not_lt.mpr this)

noncomputable def residueClassPthRoot [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω :=
  fun I => pthRoot (p := p) (coeff (p • I + finsuppOfResidues R) f)

lemma coeff_residueClassPthRoot [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) (I : Fin n →₀ ℕ) :
    coeff I (residueClassPthRoot f R) = pthRoot (p := p) (coeff (p • I + finsuppOfResidues R) f) := by
  rw [coeff_apply]; rfl

lemma coeff_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) = (coeff (multiIndexDiv p K) (g (multiIndexMod (p := p) K))) ^ p := by
  rw [map_sum]
  simp_rw [coeff_monomial_mul_pow]
  rw [Finset.sum_ite_eq]; simp

lemma eq_sum_monomial_mul_residueClassPthRoot_pow [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ R : Fin n → Fin p, monomial (finsuppOfResidues R) 1 * residueClassPthRoot f R ^ p := by
  ext K
  rw [coeff_sum_monomial_mul_pow, coeff_residueClassPthRoot, pthRoot_pow (p := p), smul_multiIndexDiv_add_multiIndexMod]

lemma hasBoundedCoeffs_residueClassPthRoot [IsAlgClosed Ω] {f : MvPowerSeries (Fin n) Ω} (hf : HasBoundedCoeffs f) (R : Fin n → Fin p) :
    HasBoundedCoeffs (residueClassPthRoot f R) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max 1 C, fun I => by
    rw [coeff_residueClassPthRoot]
    exact (norm_pthRoot_le _).trans (max_le_max le_rfl (hC _))⟩

lemma hasBoundedCoeffs_monomial (K : Fin n →₀ ℕ) : HasBoundedCoeffs (monomial K (1 : Ω)) := by
  classical
  exact ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, HasBoundedCoeffs (g R)) :
    HasBoundedCoeffs (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) :=
  hasBoundedCoeffs_sum _ _ fun R _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hg R) p)

lemma supNorm_pow_le_supNorm_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, HasBoundedCoeffs (g R))
    (J : Fin n → Fin p) : supNorm (g J) ^ p ≤ supNorm (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) := by
  rw [← supNorm_pow (hg J)]
  refine supNorm_le (supNorm_nonneg _) fun L => ?_
  rw [coeff_pow_char]
  split_ifs
  · have := norm_coeff_le_supNorm (hasBoundedCoeffs_sum_monomial_mul_pow g hg) (p • multiIndexDiv p L + finsuppOfResidues J)
    rw [coeff_sum_monomial_mul_pow, multiIndexMod_smul_add, multiIndexDiv_smul_add] at this
    exact this
  · simpa using supNorm_nonneg _

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
