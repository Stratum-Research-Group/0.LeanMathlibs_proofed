import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.WeightedSum
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma restrictedSeries_mem_residueField (B : Subfield Q) {x : Q} (hx : x ∈ B) : restriction x ∈ residueFieldMap B.subtype := by
  by_cases h : ‖x‖ ≤ 1
  · exact (mem_residueField _).2 ⟨⟨x, hx⟩, h, rfl⟩
  · have : restriction x = 0 := by simp [restriction, h]
    rw [this]; exact (residueFieldMap B.subtype).zero_mem

variable [CompleteSpace Q] {σ : Type} [Fintype σ] [LinearOrder σ]

theorem eval_generator (B : Subfield Q) (S : MvPowerSeries σ Q) (hS : IsBounded S) (hSB : ∀ I, coeff I S ∈ B)
    (hS0 : S ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : Q) (haB : a ∈ B) (ha : ‖a‖ = r) :
    ∃ T : Finset (σ →₀ ℕ), ∀ (u : Q) (w : σ → ℕ), ‖u‖ = 1 →
      Transcendental (residueFieldMap B.subtype) (restriction u) → Set.InjOn (weightedSum w) T →
      (∀ I, ‖coeff I S‖ * r ^ I.degree ≤ ‖evalAt (fun s => a * u ^ w s) S‖) ∧
      ∃ c ∈ B, c ≠ 0 ∧ ‖evalAt (fun s => a * u ^ w s) S‖ = ‖c‖ ∧
        restriction (evalAt (fun s => a * u ^ w s) S / c) ∈ IntermediateField.adjoin (residueFieldMap B.subtype) {restriction u} := by
  classical
  obtain ⟨I₁, hpos, hmax, -⟩ := exists_max_weight hS hS0 hr0 hr1
  set M := weight r S I₁ with hM
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hpos (supNorm_pos hS hS0)) hr1
  have hN' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm S * r ^ N < M := by rwa [lt_div_iff₀' (supNorm_pos hS hS0)] at hN
  have hout : ∀ I : σ →₀ ℕ, N < I.degree → weight r S I ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm S * r ^ N := fun I hI =>
    mul_le_mul (norm_coeff_le_supNorm hS I) (pow_le_pow_of_le_one hr0.le hr1.le hI.le) (pow_nonneg hr0.le _)
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg _)
  set SS := (finite_setOf_degree_le (σ := σ) N).toFinset with hSS
  set A := SS.filter fun I => weight r S I = M with hA
  set Bs := SS \ A with hBs
  have memS : ∀ I, I ∈ SS ↔ I.degree ≤ N := fun I => by simp [hSS]
  have hI₁A : I₁ ∈ A := by
    rw [hA, Finset.mem_filter, memS]
    exact ⟨by by_contra h; push Not at h; linarith [hout I₁ h, hM], rfl⟩
  obtain ⟨M2, hM2lt, hM2⟩ : ∃ M2 : ℝ, M2 < M ∧ ∀ I ∈ Bs, weight r S I ≤ M2 := by
    rcases Bs.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨0, hpos, fun I hI => by simp [hBe] at hI⟩
    · obtain ⟨I2, hI2, hI2max⟩ := Bs.exists_max_image (weight r S) hBne
      refine ⟨weight r S I2, ?_, hI2max⟩
      simp only [hBs, hA, Finset.mem_sdiff, Finset.mem_filter, not_and] at hI2
      exact lt_of_le_of_ne (hmax I2) (hI2.2 hI2.1)
  set M' := max (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm S * r ^ N) M2 with hM'
  have hM'M : M' < M := max_lt hN' hM2lt
  have hbound : ∀ I, I ∉ A → weight r S I ≤ M' := fun I hI => by
    by_cases hIS : I ∈ SS
    · have : I ∈ Bs := Finset.mem_sdiff.2 ⟨hIS, hI⟩
      exact (hM2 I this).trans (le_max_right _ _)
    · rw [memS] at hIS; push Not at hIS; exact (hout I hIS).trans (le_max_left _ _)
  refine ⟨A, fun u w hu htr hw => ?_⟩
  set t : σ → Q := fun s => a * u ^ w s with ht
  have hnt : ∀ s, ‖t s‖ ≤ r := fun s => by simp [ht, norm_mul, norm_pow, hu, ha]
  have hInD : ∀ s, ‖t s‖ < 1 := fun s => (hnt s).trans_lt hr1
  set lam := coeff I₁ S * a ^ I₁.degree with hlam
  have hlamn : ‖lam‖ = M := by rw [hlam, norm_mul, norm_pow, ha]; rfl
  have hlam0 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hlamn; linarith
  have hlamB : lam ∈ B := B.mul_mem (hSB I₁) (B.pow_mem haB _)
  set q : (σ →₀ ℕ) → Q := fun I => coeff I S * a ^ I.degree / lam with hq
  have hqB : ∀ I, q I ∈ B := fun I => B.div_mem (B.mul_mem (hSB I) (B.pow_mem haB _)) hlamB
  have hqn : ∀ I ∈ A, ‖q I‖ = 1 := fun I hI => by
    simp only [hA, Finset.mem_filter] at hI
    rw [hq, norm_div, norm_mul, norm_pow, ha, hlamn]
    have : ‖coeff I S‖ * r ^ I.degree = M := hI.2
    rw [this]; exact div_self hpos.ne'
  set tt : (σ →₀ ℕ) → Q := fun I => coeff I S * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial t I with htt
  have hts : Summable tt := summable_eval hInD hS
  set tA : (σ →₀ ℕ) → Q := fun I => if I ∈ A then tt I else 0 with htA
  have htAs : Summable tA := summable_of_ne_finset_zero (s := A) fun I hI => by simp [htA, hI]
  have hsplit : evalAt t S = ∑ I ∈ A, tt I + ∑' I, (tt I - tA I) := by
    have e1 : ∑' I, tA I = ∑ I ∈ A, tt I := by
      rw [tsum_eq_sum (s := A) (fun I hI => by simp [htA, hI])]
      exact Finset.sum_congr rfl fun I hI => by simp [htA, hI]
    rw [← e1, ← Summable.tsum_add htAs (hts.sub htAs)]
    show ∑' I, tt I = _
    congr 1; funext I; ring
  have hSumEqMul : ∑ I ∈ A, tt I = lam * ∑ I ∈ A, q I * u ^ weightedSum w I := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [htt, ht, weight_monotone, hq]
    field_simp
  have hterm : ∀ I ∈ A, ‖q I * u ^ weightedSum w I‖ ≤ 1 := fun I hI => by
    rw [norm_mul, norm_pow, hu, one_pow, mul_one, hqn I hI]
  have hle : ‖∑ I ∈ A, q I * u ^ weightedSum w I‖ ≤ 1 := norm_sum_le_one _ _ hterm
  set Pol : (residueFieldMap B.subtype)[X] := ∑ I ∈ A,
    Polynomial.C (⟨restriction (q I), restrictedSeries_mem_residueField B (hqB I)⟩ : residueFieldMap B.subtype) * Polynomial.X ^ weightedSum w I with hPol
  have hPolE : Polynomial.aeval (restriction u) Pol = restriction (∑ I ∈ A, q I * u ^ weightedSum w I) := by
    rw [restrictedSeries_sum _ _ hterm]
    simp only [hPol, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [residue_mul (hqn I hI).le (by rw [norm_pow, hu, one_pow]), residue_pow hu.le]; rfl
  have hPol0 : Pol ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff (weightedSum w I₁)) h0
    simp only [hPol, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single I₁] at hc
    · simp only [if_true, mul_one] at hc
      have hc' := congrArg Subtype.val hc
      exact (residue_ne_zero_iff (hqn I₁ hI₁A).le).2 (hqn I₁ hI₁A) hc'
    · intro I hI hne
      have : weightedSum w I₁ ≠ weightedSum w I := fun h => hne (hw hI hI₁A h.symm)
      simp [this]
    · intro h; exact absurd hI₁A h
  have hne : Polynomial.aeval (restriction u) Pol ≠ 0 := fun h => htr ⟨Pol, hPol0, h⟩
  have hSumNormOne : ‖∑ I ∈ A, q I * u ^ weightedSum w I‖ = 1 := (residue_ne_zero_iff hle).1 (by rw [← hPolE]; exact hne)
  have hAn : ‖∑ I ∈ A, tt I‖ = M := by rw [hSumEqMul, norm_mul, hSumNormOne, mul_one, hlamn]
  have hrest : ‖∑' I, (tt I - tA I)‖ ≤ M' := by
    refine norm_tsum_le_of_le ((le_max_left _ _).trans' (mul_nonneg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg _)
      (pow_nonneg hr0.le _))) fun I => ?_
    by_cases hI : I ∈ A
    · simp [htA, hI]; exact (le_max_left _ _).trans' (mul_nonneg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg _) (pow_nonneg hr0.le _))
    · simp only [htA, hI, if_false, sub_zero, htt, norm_mul]
      refine le_trans ?_ (hbound I hI)
      exact mul_le_mul_of_nonneg_left (norm_monomial_le hr0.le hnt I) (norm_nonneg _)
  have hev : ‖evalAt t S‖ = M := by
    rw [hsplit]
    have hlt : ‖∑' I, (tt I - tA I)‖ < ‖∑ I ∈ A, tt I‖ := by rw [hAn]; exact hrest.trans_lt hM'M
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', hAn]
    exact max_eq_left (hlt.le.trans hAn.le)
  refine ⟨fun I => hev ▸ hmax I, lam, hlamB, hlam0, by rw [hev, hlamn], ?_⟩
  have e1 : evalAt t S / lam = ∑ I ∈ A, q I * u ^ weightedSum w I + (∑' I, (tt I - tA I)) / lam := by
    rw [hsplit, add_div, hSumEqMul, mul_div_cancel_left₀ _ hlam0]
  have hsmall : ‖(∑' I, (tt I - tA I)) / lam‖ < 1 := by
    rw [norm_div, hlamn, div_lt_one hpos]; exact hrest.trans_lt hM'M
  have hn1 : ‖evalAt t S / lam‖ ≤ 1 := by rw [norm_div, hev, hlamn, div_self hpos.ne']
  have hrs : restriction (evalAt t S / lam) = restriction (∑ I ∈ A, q I * u ^ weightedSum w I) := by
    apply (residue_eq_iff hn1 hle).2; rw [e1, add_sub_cancel_left]; exact hsmall
  rw [hrs, ← hPolE]
  exact (IntermediateField.mem_adjoin_simple_iff _ _).2 ⟨Pol, 1, by simp⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
