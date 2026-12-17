import Foliation.AllRanks.Resolution.ExtendDerivationToKummerChart

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

lemma intDerivation_map_add {A : Type*} [CommRing A] (D : IntDerivation A) (a b : A) : D (a + b) = D a + D b :=
  _root_.map_add D a b

lemma intDerivation_map_zero {A : Type*} [CommRing A] (D : IntDerivation A) : D 0 = 0 := _root_.map_zero D

section actL
variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)

lemma actionLocal_apply_add (η : Fin r → ci.AdjoinRadicalAway) (a b : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt η (a + b) = ci.actionLocal Dt η a + ci.actionLocal Dt η b := by
  simp only [BlowupChartData.actionLocal, intDerivation_map_add, mul_add, Finset.sum_add_distrib]

lemma actionLocal_apply_zero (η : Fin r → ci.AdjoinRadicalAway) : ci.actionLocal Dt η 0 = 0 := by
  simp only [BlowupChartData.actionLocal, intDerivation_map_zero, mul_zero, Finset.sum_const_zero]

lemma actionLocal_apply_mul (η : Fin r → ci.AdjoinRadicalAway) (a b : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt η (a * b) = a * ci.actionLocal Dt η b + b * ci.actionLocal Dt η a := by
  simp only [BlowupChartData.actionLocal, BlowupChartRing.der_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma actionLocal_apply_one (η : Fin r → ci.AdjoinRadicalAway) : ci.actionLocal Dt η 1 = 0 := by
  simp only [BlowupChartData.actionLocal, BlowupChartRing.der_one, mul_zero, Finset.sum_const_zero]

lemma actionLocal_apply_natCast (η : Fin r → ci.AdjoinRadicalAway) (n : ℕ) : ci.actionLocal Dt η (n : ci.AdjoinRadicalAway) = 0 := by
  simp only [BlowupChartData.actionLocal, BlowupChartRing.der_natCast, mul_zero, Finset.sum_const_zero]

lemma actionLocal_apply_pow (η : Fin r → ci.AdjoinRadicalAway) (a : ci.AdjoinRadicalAway) (n : ℕ) :
    ci.actionLocal Dt η (a ^ n) = (n : ci.AdjoinRadicalAway) * a ^ (n - 1) * ci.actionLocal Dt η a := by
  simp only [BlowupChartData.actionLocal, BlowupChartRing.der_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma actionLocal_add_field (η ζ : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (η + ζ) g = ci.actionLocal Dt η g + ci.actionLocal Dt ζ g := by
  simp only [BlowupChartData.actionLocal, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma actionLocal_sub_field (η ζ : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (η - ζ) g = ci.actionLocal Dt η g - ci.actionLocal Dt ζ g := by
  simp only [BlowupChartData.actionLocal, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma actionLocal_zero_field (g : ci.AdjoinRadicalAway) : ci.actionLocal Dt 0 g = 0 := by
  simp only [BlowupChartData.actionLocal, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

lemma actionLocal_smul_field (c : ci.AdjoinRadicalAway) (η : Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (c • η) g = c * ci.actionLocal Dt η g := by
  simp only [BlowupChartData.actionLocal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma actionLocal_sum_field {α : Type*} (s : Finset α) (η : α → Fin r → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (∑ a ∈ s, η a) g = ∑ a ∈ s, ci.actionLocal Dt (η a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, actionLocal_zero_field]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, actionLocal_add_field, ih]

lemma actionLocal_apply_radicalInv (η : Fin r → ci.AdjoinRadicalAway) :
    ci.actionLocal Dt η ci.radicalInv = -(ci.radicalInv ^ 2) * ci.actionLocal Dt η ci.radical := by
  have h := actionLocal_apply_mul ci Dt η ci.radicalInv ci.radical
  rw [BlowupChartRing.radicalInv_mul_radical, actionLocal_apply_one] at h
  have hs := BlowupChartRing.radical_mul_radicalInv ci
  linear_combination (-ci.radicalInv) * h - ci.actionLocal Dt η ci.radicalInv * hs

def kummerRootPowSmulField (e : ℕ) (η : Fin r → M) : Fin r → ci.AdjoinRadicalAway := fun i => ci.radical ^ e * ci.toAdjoinRadicalAway (η i)

lemma actionLocal_kummerRootPowSmulField (e : ℕ) (η : Fin r → M) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (kummerRootPowSmulField ci e η) g = ci.radical ^ e * ci.actionLocal Dt (ci.fieldToLocal η) g := by
  simp only [BlowupChartData.actionLocal, kummerRootPowSmulField, BlowupChartData.fieldToLocal, Finset.mul_sum, mul_assoc]

lemma actionLocal_mem_chartRing_of_mem_on_generators (ξ : Fin r → ci.AdjoinRadicalAway) (h0 : ∀ f, ci.actionLocal Dt ξ (ci.toAdjoinRadicalAway f) ∈ ci.chartRing)
    (hs : ci.actionLocal Dt ξ ci.radical ∈ ci.chartRing)
    (hg : ∀ q ∈ ci.idealGens, ci.actionLocal Dt ξ (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))) ∈ ci.chartRing) :
    ∀ g ∈ ci.chartRing, ci.actionLocal Dt ξ g ∈ ci.chartRing := by
  intro g hg'
  induction hg' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact hs
    · exact hg q hq
  | algebraMap f => exact h0 f
  | add x y _ _ ihx ihy => rw [actionLocal_apply_add]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy => rw [actionLocal_apply_mul]; exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

lemma weight_mul_degree_ne_zero (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) : ci.denominator * ci.exponent ≠ 0 :=
  Nat.mul_ne_zero (by omega) (by omega)

def invWeightMulDegree (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) : M :=
  ((hunit (ci.denominator * ci.exponent) (weight_mul_degree_ne_zero ci hw hN)).unit⁻¹ : Mˣ)

lemma weight_mul_degree_mul_invWeightMulDegree (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) :
    ((ci.denominator * ci.exponent : ℕ) : M) * invWeightMulDegree ci hunit hw hN = 1 := by
  have := (hunit (ci.denominator * ci.exponent) (weight_mul_degree_ne_zero ci hw hN)).mul_val_inv
  simpa [invWeightMulDegree] using this

lemma weight_cast_ne_zero (hw : 1 ≤ ci.denominator) : (ci.denominator : ℚ) ≠ 0 := by
  have : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
  exact this.ne'

end actL

section ext
variable {M : Type u} [CommRing M] (Δ : DerivationDatum M) (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma isActionExtension_apply_ι (hE : ci.IsActionExtension Δ rfl Dt) (i : Fin Δ.rank) (f : M) :
    Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f) := by
  have := hE i f
  simpa only [Fin.cast_eq_self] using this

lemma actionLocal_fieldToLocal_ι_eq_ι_act (hE : ci.IsActionExtension Δ rfl Dt) (η : Fin Δ.rank → M) (f : M) :
    ci.actionLocal Dt (ci.fieldToLocal η) (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.action η f) := by
  simp only [BlowupChartData.actionLocal, BlowupChartData.fieldToLocal, isActionExtension_apply_ι Δ ci Dt hE, DerivationDatum.action, _root_.map_sum, _root_.map_mul]

lemma actionLocal_kummerRootPowSmulField_ι (hE : ci.IsActionExtension Δ rfl Dt) (e : ℕ) (η : Fin Δ.rank → M) (f : M) :
    ci.actionLocal Dt (kummerRootPowSmulField ci e η) (ci.toAdjoinRadicalAway f) = ci.radical ^ e * ci.toAdjoinRadicalAway (Δ.action η f) := by
  rw [actionLocal_kummerRootPowSmulField, actionLocal_fieldToLocal_ι_eq_ι_act Δ ci Dt hE]

variable (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)

lemma actionLocal_fieldToLocal_radical_eq (hE : ci.IsActionExtension Δ rfl Dt) (η : Fin Δ.rank → M) :
    ci.actionLocal Dt (ci.fieldToLocal η) ci.radical =
      ci.toAdjoinRadicalAway (invWeightMulDegree ci hunit hw hN) * ci.toAdjoinRadicalAway (Δ.action η ci.radicand) * ci.radicalZpow (1 - (ci.denominator * ci.exponent : ℕ)) := by
  have key : ∀ i, Dt i ci.radical =
      ci.toAdjoinRadicalAway (invWeightMulDegree ci hunit hw hN) * ci.toAdjoinRadicalAway (Δ.derivation i ci.radicand) * ci.radicalZpow (1 - (ci.denominator * ci.exponent : ℕ)) := by
    intro i
    have e := BlowupChartRing.natCast_mul_radical_pow_mul_der_radical ci (Dt i)
    rw [isActionExtension_apply_ι Δ ci Dt hE] at e
    have h1 : ci.toAdjoinRadicalAway ((ci.denominator * ci.exponent : ℕ) : M) * ci.toAdjoinRadicalAway (invWeightMulDegree ci hunit hw hN) = 1 := by
      rw [← _root_.map_mul, weight_mul_degree_mul_invWeightMulDegree, _root_.map_one]
    have hnat : ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway ((ci.denominator * ci.exponent : ℕ) : M) := by
      rw [_root_.map_natCast]
    have hsp : ci.radicalZpow (1 - (ci.denominator * ci.exponent : ℕ)) * ci.radical ^ (ci.denominator * ci.exponent - 1) = 1 := by
      have hn1 : ((ci.denominator * ci.exponent - 1 : ℕ) : ℤ) = ((ci.denominator * ci.exponent : ℕ) : ℤ) - 1 := by
        have := weight_mul_degree_ne_zero ci hw hN
        omega
      rw [← BlowupChartRing.radicalZpow_natCast, ← BlowupChartRing.radicalZpow_add, hn1, show (1 : ℤ) - ((ci.denominator * ci.exponent : ℕ) : ℤ) +
        (((ci.denominator * ci.exponent : ℕ) : ℤ) - 1) = 0 by ring, BlowupChartRing.radicalZpow_zero]
    rw [← e, hnat]
    linear_combination (-(Dt i ci.radical) * ci.radicalZpow (1 - (ci.denominator * ci.exponent : ℕ)) *
      ci.radical ^ (ci.denominator * ci.exponent - 1)) * h1 + (-(Dt i ci.radical)) * hsp
  simp only [BlowupChartData.actionLocal, BlowupChartData.fieldToLocal, key, DerivationDatum.action, _root_.map_sum, _root_.map_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def kummerRootPowSmulFieldCoeff (η : Fin Δ.rank → M) (e : ℕ) : ci.AdjoinRadicalAway :=
  ci.toAdjoinRadicalAway (invWeightMulDegree ci hunit hw hN) * (ci.toAdjoinRadicalAway (Δ.action η ci.radicand) * ci.radicalZpow (-(((ci.denominator * ci.exponent : ℕ) : ℤ) - e)))

lemma actionLocal_kummerRootPowSmulField_radical (hE : ci.IsActionExtension Δ rfl Dt) (e : ℕ) (η : Fin Δ.rank → M) :
    ci.actionLocal Dt (kummerRootPowSmulField ci e η) ci.radical = ci.radical * kummerRootPowSmulFieldCoeff Δ ci hunit hw hN η e := by
  rw [actionLocal_kummerRootPowSmulField, actionLocal_fieldToLocal_radical_eq Δ ci Dt hunit hw hN hE, kummerRootPowSmulFieldCoeff, ← BlowupChartRing.radicalZpow_natCast, ← BlowupChartRing.radicalZpow_one ci]
  have : ci.radicalZpow (e : ℤ) * ci.radicalZpow (1 - (ci.denominator * ci.exponent : ℕ)) =
      ci.radicalZpow 1 * ci.radicalZpow (-(((ci.denominator * ci.exponent : ℕ) : ℤ) - e)) := by
    rw [← BlowupChartRing.radicalZpow_add, ← BlowupChartRing.radicalZpow_add]; congr 1; ring
  linear_combination (ci.toAdjoinRadicalAway (invWeightMulDegree ci hunit hw hN) * ci.toAdjoinRadicalAway (Δ.action η ci.radicand)) * this

lemma kummerRootPowSmulFieldCoeff_mem_chartRing (e : ℕ) (η : Fin Δ.rank → M) (hη : Δ.HasDegree ci.reesIdeal η ((e : ℚ) / ci.denominator))
    (hF : ci.radicand ∈ ci.reesIdeal ci.exponent) : kummerRootPowSmulFieldCoeff Δ ci hunit hw hN η e ∈ ci.chartRing := by
  apply mul_mem (BlowupChartRing.ι_mem ci _)
  apply BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
  have h := hη _ _ hF
  convert h using 2
  have := weight_cast_ne_zero ci hw
  push_cast
  field_simp

lemma kummerRootPowSmulField_stabilizes_chartRing (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hE : ci.IsActionExtension Δ rfl Dt) (e : ℕ) (η : Fin Δ.rank → M)
    (hη : Δ.HasDegree ci.reesIdeal η ((e : ℚ) / ci.denominator)) (hF : ci.radicand ∈ ci.reesIdeal ci.exponent) :
    (∀ g ∈ ci.chartRing, ci.actionLocal Dt (kummerRootPowSmulField ci e η) g ∈ ci.chartRing) ∧
    ∃ m ∈ ci.chartRing, ci.actionLocal Dt (kummerRootPowSmulField ci e η) ci.radical = ci.radical * m := by
  have hl := kummerRootPowSmulFieldCoeff_mem_chartRing Δ ci hunit hw hN e η hη hF
  have hs := actionLocal_kummerRootPowSmulField_radical Δ ci Dt hunit hw hN hE e η
  refine ⟨?_, ⟨_, hl, hs⟩⟩
  apply actionLocal_mem_chartRing_of_mem_on_generators
  · intro f
    rw [actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE]
    exact mul_mem (pow_mem ci.radical_mem_chartRing e) (BlowupChartRing.ι_mem ci _)
  · rw [hs]; exact mul_mem ci.radical_mem_chartRing hl
  · intro q hq
    obtain ⟨g, n⟩ := q
    have hgJ : g ∈ ci.reesIdeal ((n : ℚ) / ci.denominator) := by
      have hp : ((g, (n : ℚ) / ci.denominator) : M × ℚ) ∈ ci.reesGens := ⟨g, n, hq, rfl⟩
      exact fst_mem_rees_of_mem_gens ci.reesGens hp le_rfl
    have hgen : ci.toAdjoinRadicalAway g * ci.radicalZpow (-(n : ℤ)) ∈ ci.chartRing :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨(g, n), hq, rfl⟩)
    have e1 : ci.actionLocal Dt (kummerRootPowSmulField ci e η) (ci.toAdjoinRadicalAway g * ci.radicalZpow (-(n : ℤ))) =
        ci.toAdjoinRadicalAway (Δ.action η g) * ci.radicalZpow (-((n : ℤ) - e)) -
          (n : ci.AdjoinRadicalAway) * (ci.toAdjoinRadicalAway g * ci.radicalZpow (-(n : ℤ))) * kummerRootPowSmulFieldCoeff Δ ci hunit hw hN η e := by
      rw [actionLocal_apply_mul, actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE, BlowupChartRing.radicalZpow_neg_natCast, actionLocal_apply_pow, actionLocal_apply_radicalInv, hs]
      have hsp : ci.radical ^ e * ci.radicalInv ^ n = ci.radicalZpow (-((n : ℤ) - e)) := by
        rw [← BlowupChartRing.radicalZpow_natCast, ← BlowupChartRing.radicalZpow_neg_natCast, ← BlowupChartRing.radicalZpow_add]; congr 1; ring
      rw [← hsp]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [mul_comm]
      · have hp : ci.radicalInv ^ n = ci.radicalInv ^ (n - 1) * ci.radicalInv := by
          rw [← pow_succ]; congr 1; omega
        rw [hp]
        linear_combination (-(n : ci.AdjoinRadicalAway) * ci.toAdjoinRadicalAway g * ci.radicalInv ^ (n - 1) * ci.radicalInv *
          kummerRootPowSmulFieldCoeff Δ ci hunit hw hN η e) * BlowupChartRing.radical_mul_radicalInv ci
    rw [e1]
    apply sub_mem
    · apply BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
      have h := hη _ _ hgJ
      convert h using 2
      have := weight_cast_ne_zero ci hw
      push_cast
      field_simp
    · exact mul_mem (mul_mem (natCast_mem _ n) hgen) hl

end ext

end

end Foliation.AllRanks.Resolution
