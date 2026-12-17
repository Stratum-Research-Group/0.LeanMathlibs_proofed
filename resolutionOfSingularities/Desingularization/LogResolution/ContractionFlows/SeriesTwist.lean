import Desingularization.LogResolution.ContractionFlows.MonomialSeriesExpansion
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries

section
variable {A : Type u} [CommRing A] (φ : A →+* PowerSeries A)

noncomputable def twist (f : PowerSeries A) : PowerSeries A :=
  mk fun n => ∑ i ∈ Finset.range (n + 1), coeff (n - i) (φ (coeff i f))

lemma coeff_twist (f : PowerSeries A) (n : ℕ) :
    coeff n (twist φ f) = ∑ i ∈ Finset.range (n + 1), coeff (n - i) (φ (coeff i f)) := by
  rw [twist, coeff_mk]

lemma coeff_twist_congr {f g : PowerSeries A} {n : ℕ} (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (twist φ f) = coeff n (twist φ g) := by
  rw [coeff_twist, coeff_twist]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

lemma twist_add (f g : PowerSeries A) : twist φ (f + g) = twist φ f + twist φ g := by
  ext n; simp only [coeff_twist, map_add, ← Finset.sum_add_distrib]

lemma coeff_twist_eq_coeff_eval₂_trunc {f : PowerSeries A} {n N : ℕ} (hn : n < N) :
    coeff n (twist φ f) = coeff n ((trunc N f).eval₂ φ X) := by
  rw [eval₂_trunc_eq_sum_range, map_sum, coeff_twist]
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := Finset.range_subset_range.2 hn
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_mul_X_pow', if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  · intro i _ hi
    rw [coeff_mul_X_pow', if_neg]
    simp only [Finset.mem_range, not_lt] at hi
    omega

lemma twist_coe (P : Polynomial A) : twist φ (P : PowerSeries A) = P.eval₂ φ X := by
  ext n
  rw [coeff_twist_eq_coeff_eval₂_trunc φ (Nat.lt_succ_self _ |>.trans_le (le_max_left (n + 1) (P.natDegree + 1))),
    trunc_coe_eq_self]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

lemma coeff_eval₂_eq_coeff_eval₂_trunc (P : Polynomial A) {n N : ℕ} (hn : n < N) :
    coeff n (P.eval₂ φ X) = coeff n ((trunc N (P : PowerSeries A)).eval₂ φ X) := by
  rw [← coeff_twist_eq_coeff_eval₂_trunc φ hn, twist_coe]

lemma twist_mul (f g : PowerSeries A) : twist φ (f * g) = twist φ f * twist φ g := by
  ext n
  have hN : n < n + 1 := Nat.lt_succ_self n
  rw [coeff_twist_eq_coeff_eval₂_trunc φ hN, ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← coeff_eval₂_eq_coeff_eval₂_trunc φ _ hN,
    Polynomial.eval₂_mul, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have h1 : x.1 < n + 1 := by omega
  have h2 : x.2 < n + 1 := by omega
  rw [coeff_twist_eq_coeff_eval₂_trunc φ h1, coeff_twist_eq_coeff_eval₂_trunc φ h2]

lemma twist_C_mul_X_pow (a : A) (e : ℕ) : twist φ (C a * X ^ e) = φ a * X ^ e := by
  ext n
  rw [coeff_twist, coeff_mul_X_pow']
  simp only [coeff_C_mul_X_pow]
  split_ifs with he
  · rw [Finset.sum_eq_single e]
    · simp
    · intro i _ hie; simp [hie]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le he)) h
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ e := by
      intro h; subst h; exact he (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    simp [this]

lemma twist_C (a : A) : twist φ (C a) = φ a := by simpa using twist_C_mul_X_pow φ a 0

noncomputable def twistRingHom : PowerSeries A →+* PowerSeries A where
  toFun := twist φ
  map_one' := by simpa using twist_C φ 1
  map_mul' := twist_mul φ
  map_zero' := by simpa using twist_C φ 0
  map_add' := twist_add φ

lemma twistRingHom_apply (f : PowerSeries A) : twistRingHom φ f = twist φ f := rfl

lemma twistRingHom_X : twistRingHom φ X = X := by
  have := twist_C_mul_X_pow φ 1 1
  rw [twistRingHom_apply]
  simpa using this

end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
