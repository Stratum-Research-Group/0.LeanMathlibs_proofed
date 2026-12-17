import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PerturbationInvariance
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma radical_pow {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    {j : ℕ} {w : Fin j → series j P} (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) {e : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hr : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c) (a : ℕ) :
    radius w (p ^ (e + a)) c := by
  have : CharP (series j P) p := charP_of_injective_algebraMap (algebraMap P (series j P)).injective p
  intro f hf
  obtain ⟨g, hg, hb⟩ := hr f hf
  have hs : HasSubst w := hasSubst_C fun m => (hw m).2
  refine ⟨g ^ p ^ a, isIntegral_pow hg _, ?_⟩
  have e1 : f ^ p ^ (e + a) - subst w (g ^ p ^ a) = (f ^ p ^ e - subst w g) ^ p ^ a := by
    rw [sub_pow_char_pow, subst_pow hs, ← pow_mul, ← pow_add]
  have hB : IsBounded (f ^ p ^ e - subst w g) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isIntegral (isIntegral_pow hf _)) (isBounded_subst hw (hasBoundedCoeffs_of_isIntegral hg))
  rw [e1, supNorm_pow hB]
  exact (pow_le_pow_left₀ (supNorm_nonneg _) hb _).trans
    (pow_le_of_le_one hc0 hc1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

lemma dvd_of_mul_eq {p : ℕ} (hp : p.Prime) {d o m N k : ℕ} (hd : d ≠ 0) (hdk : d ≤ k)
    (h : d * o = p ^ k * m) (hm : p ^ N ∣ m) : p ^ N ∣ o := by
  obtain ⟨v, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have hd'0 : d' ≠ 0 := by rintro rfl; simp at hd
  have hv : v < p ^ v * d' := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd'0))
  have hvk : v ≤ k := by omega
  have h2 : d' * o = p ^ (k - v) * m := by
    have hpv : 0 < p ^ v := pow_pos hp.pos v
    have : p ^ v * (d' * o) = p ^ v * (p ^ (k - v) * m) := by
      rw [← mul_assoc, h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hvk]
    exact Nat.eq_of_mul_eq_mul_left hpv this
  have h3 : p ^ N ∣ d' * o := by rw [h2]; exact Dvd.dvd.mul_left hm _
  have hcop : Nat.Coprime (p ^ N) d' :=
    Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).2 hd')
  exact hcop.dvd_of_dvd_mul_left h3

lemma dvd_primeOrder {P : Type u} [NormedField P] [IsUltrametricDist P] {x : PowerSeries P} {q : ℕ}
    (h : ∀ n, ¬ q ∣ n → PowerSeries.coeff n x = 0) {m : ℕ} (hm : polynomialOrder x = m) : q ∣ m := by
  by_contra hc
  have := (order_eq_coe.1 hm).1
  rw [h m hc, norm_zero] at this
  exact absurd this (by norm_num)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
