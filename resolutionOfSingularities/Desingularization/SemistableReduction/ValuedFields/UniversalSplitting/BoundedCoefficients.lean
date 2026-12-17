import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem isIntegral_powerSeries_iff (f : PowerSeries Q) : IntegralityCondition f ↔ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1 := by
  constructor
  · intro h n; exact h (Finsupp.single () n)
  · intro h I
    have : I = Finsupp.single () (I ()) := by ext; simp
    rw [this]; exact h (I ())

theorem hasBoundedCoeffs_mul {a b : MvPowerSeries σ Q} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A)
    (hb : IntegralityCondition b) : ∀ I, ‖MvPowerSeries.coeff I (a * b)‖ ≤ A := by
  classical
  intro I
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA fun x _ => ?_
  rw [norm_mul]
  calc ‖MvPowerSeries.coeff x.1 a‖ * ‖MvPowerSeries.coeff x.2 b‖ ≤ A * 1 :=
        mul_le_mul (ha _) (hb _) (norm_nonneg _) hA
    _ = A := mul_one A

theorem isIntegral_mul {a b : MvPowerSeries σ Q} (ha : IntegralityCondition a) (hb : IntegralityCondition b) : IntegralityCondition (a * b) :=
  hasBoundedCoeffs_mul zero_le_one ha hb

theorem isIntegral_one : IntegralityCondition (1 : MvPowerSeries σ Q) := by
  classical
  intro I
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem isIntegral_pow {a : MvPowerSeries σ Q} (ha : IntegralityCondition a) (n : ℕ) : IntegralityCondition (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih ha

theorem hasBoundedCoeffs_sub {a b : MvPowerSeries σ Q} {A : ℝ} (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A)
    (hb : ∀ I, ‖MvPowerSeries.coeff I b‖ ≤ A) : ∀ I, ‖MvPowerSeries.coeff I (a - b)‖ ≤ A := by
  intro I; rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (by rw [norm_neg]; exact hb I))

theorem hasBoundedCoeffs_C_mul {a : MvPowerSeries σ Q} {A : ℝ} (c : Q) (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.C c * a)‖ ≤ ‖c‖ * A := by
  intro I; rw [MvPowerSeries.coeff_C_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (ha I) (norm_nonneg _)

theorem hasBoundedCoeffs_C {A : ℝ} (c : Q) (hc : ‖c‖ ≤ A) (hA : 0 ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.C c : MvPowerSeries σ Q)‖ ≤ A := by
  classical
  intro I; rw [MvPowerSeries.coeff_C]; split_ifs
  · exact hc
  · simpa using hA

theorem hasBoundedCoeffs_subst {a : MvPowerSeries σ Q} (ha : IntegralityCondition a) (ha0 : MvPowerSeries.constantCoeff a = 0)
    {f : PowerSeries Q} {A : ℝ} (hA : 0 ≤ A) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (PowerSeries.subst a f)‖ ≤ A := by
  classical
  intro I
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [PowerSeries.coeff_subst hs]
  have hfin := PowerSeries.coeff_subst_finite hs f I
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖PowerSeries.coeff d f‖ * ‖MvPowerSeries.coeff I (a ^ d)‖ ≤ A * 1 :=
        mul_le_mul (hf d) (isIntegral_pow ha d I) (norm_nonneg _) hA
    _ = A := mul_one A

end

section
variable {σ : Type} {Q : Type u} [Field Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p]

theorem charP_mvPolynomial : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

theorem coeff_pow_smul (x : MvPowerSeries σ Q) (J : σ →₀ ℕ) :
    MvPowerSeries.coeff (p • J) (x ^ p) = MvPowerSeries.coeff J x ^ p := by
  rw [← MvPowerSeries.map_frobenius_expand p hp.out.ne_zero, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_smul, frobenius_def]

theorem coeff_pow_of_not_dvd (x : MvPowerSeries σ Q) {I : σ →₀ ℕ} {i : σ} (h : ¬ p ∣ I i) :
    MvPowerSeries.coeff I (x ^ p) = 0 := by
  rw [← MvPowerSeries.map_frobenius_expand p hp.out.ne_zero, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd _ _ _ h, map_zero]

theorem eq_of_definingEquation {x x' : MvPowerSeries σ Q} {c : Q} (hc : c ≠ 0)
    (h : x ^ p - MvPowerSeries.C c * x = x' ^ p - MvPowerSeries.C c * x')
    (h0 : MvPowerSeries.constantCoeff x = MvPowerSeries.constantCoeff x') : x = x' := by
  have := charP_mvPolynomial (σ := σ) (Q := Q) p
  set D := x - x' with hD
  have hDp : D ^ p = MvPowerSeries.C c * D := by
    rw [hD, sub_pow_char]; linear_combination h
  rw [← sub_eq_zero]
  ext I
  rw [map_zero]
  induction hn : I.degree using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
  have key : c * MvPowerSeries.coeff I D = 0 := by
    rw [← MvPowerSeries.coeff_C_mul, ← hDp]
    by_cases hall : ∀ i, p ∣ I i
    · set J : σ →₀ ℕ := Finsupp.mapRange (fun a => a / p) (by simp) I with hJ
      have hEqCharSmul : I = p • J := by
        ext i; simp only [hJ, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
        exact (Nat.mul_div_cancel' (hall i)).symm
      rw [hEqCharSmul, coeff_pow_smul, ih J.degree ?_ J rfl, zero_pow hp.out.ne_zero]
      have hJ0 : J ≠ 0 := by rintro h0; apply hI; rw [hEqCharSmul, h0, smul_zero]
      have hdeg : I.degree = p * J.degree := by rw [hEqCharSmul, map_nsmul, smul_eq_mul]
      have hpos : 0 < J.degree := by
        rcases Nat.eq_zero_or_pos J.degree with h1 | h1
        · exact absurd ((Finsupp.degree_eq_zero_iff J).1 h1) hJ0
        · exact h1
      rw [← hn, hdeg]
      have := hp.out.two_le
      nlinarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact coeff_pow_of_not_dvd p D hi
  rcases mul_eq_zero.1 key with h1 | h1
  · exact absurd h1 hc
  · exact h1

end

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (p : ℕ) [hp : Fact p.Prime]
  [CharP Q p]

theorem isIntegral_of_definingEquation {x : MvPowerSeries σ Q} (hx : ∃ C : ℝ, ∀ I, ‖MvPowerSeries.coeff I x‖ ≤ C) {c : Q}
    (hc : ‖c‖ < 1) (hR : IntegralityCondition (x ^ p - MvPowerSeries.C c * x)) : IntegralityCondition x := by
  classical
  by_contra hne
  simp only [IntegralityCondition, not_forall, not_le] at hne
  obtain ⟨C, hC⟩ := hx
  obtain ⟨I0, hI0⟩ := hne
  have hbdd : BddAbove (Set.range fun I => ‖MvPowerSeries.coeff I x‖) :=
    ⟨C, by rintro _ ⟨I, rfl⟩; exact hC I⟩
  set s := ⨆ I, ‖MvPowerSeries.coeff I x‖ with hs
  have hle : ∀ I, ‖MvPowerSeries.coeff I x‖ ≤ s := fun I => le_ciSup hbdd I
  have hs1 : 1 < s := hI0.trans_le (hle I0)
  have hcs : ‖c‖ * s < s := by nlinarith [norm_nonneg c]
  have hm : max 1 (‖c‖ * s) < s := max_lt hs1 hcs
  obtain ⟨J, hJ⟩ := exists_lt_of_lt_ciSup hm
  have hJ1 : 1 < ‖MvPowerSeries.coeff J x‖ := (le_max_left _ _).trans_lt hJ
  have hpow : ‖MvPowerSeries.coeff J x‖ ≤ ‖MvPowerSeries.coeff J x‖ ^ p :=
    le_self_pow₀ hJ1.le hp.out.ne_zero
  have hb : ‖c * MvPowerSeries.coeff (p • J) x‖ < ‖MvPowerSeries.coeff J x ^ p‖ := by
    rw [norm_mul, norm_pow]
    calc ‖c‖ * ‖MvPowerSeries.coeff (p • J) x‖ ≤ ‖c‖ * s :=
          mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)
      _ ≤ max 1 (‖c‖ * s) := le_max_right _ _
      _ < _ := hJ
      _ ≤ _ := hpow
  have hR' := hR (p • J)
  rw [map_sub, coeff_pow_smul, MvPowerSeries.coeff_C_mul] at hR'
  have h3 := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff J x ^ p - c * MvPowerSeries.coeff (p • J) x)
    (c * MvPowerSeries.coeff (p • J) x)
  rw [sub_add_cancel] at h3
  have h4 : ‖MvPowerSeries.coeff J x ^ p‖ ≤ 1 := by
    rcases le_max_iff.1 h3 with h5 | h5
    · exact h5.trans hR'
    · exact absurd h5 (not_le.2 hb)
  rw [norm_pow] at h4
  linarith

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
