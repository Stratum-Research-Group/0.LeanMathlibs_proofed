import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ClosedSubringApproximation
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

namespace WeightedTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def leadingSupport (j N : ℕ) : Finset (Fin j →₀ ℕ) :=
  (finite_setOf_degree_le (σ := Fin j) N).toFinset

lemma mem_leadingSet {N : ℕ} {I : Fin j →₀ ℕ} : I ∈ leadingSupport j N ↔ I.degree ≤ N := by
  simp [leadingSupport]

noncomputable def leadingMonomial (G : Fin j → P[X]) (I : Fin j →₀ ℕ) : P[X] := I.prod fun l e => G l ^ e

noncomputable def weightedTruncation (β : MvPowerSeries (Fin j) P) (G : Fin j → P[X]) (H : P[X]) (N : ℕ) : P[X] :=
  ∑ I ∈ leadingSupport j N, Polynomial.C (MvPowerSeries.coeff I β) * leadingMonomial G I * H ^ (N - I.degree)

variable {Q : Type u} [NormedField Q]

lemma eval₂_monomial_le (ι : P →+* Q) (t : Q) (G : Fin j → P[X]) (I : Fin j →₀ ℕ) :
    (leadingMonomial G I).eval₂ ι t = I.prod fun l e => (G l).eval₂ ι t ^ e := by
  simp [leadingMonomial, Finsupp.prod, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow]

lemma monomial_div_mul (g : Fin j → Q) {h : Q} (hh : h ≠ 0) (I : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => g l / h) I * h ^ I.degree = I.prod fun l e => g l ^ e := by
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← mul_pow, div_mul_cancel₀ _ hh]

lemma leading_eq (ι : P →+* Q) (t : Q) (β : MvPowerSeries (Fin j) P) (G : Fin j → P[X]) (H : P[X])
    (N : ℕ) (hH : H.eval₂ ι t ≠ 0) :
    ∑ I ∈ leadingSupport j N, MvPowerSeries.coeff I (MvPowerSeries.map ι β) *
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => (G l).eval₂ ι t / H.eval₂ ι t) I =
    (weightedTruncation β G H N).eval₂ ι t / H.eval₂ ι t ^ N := by
  rw [weightedTruncation, Polynomial.eval₂_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hd := mem_leadingSet.1 hI
  rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_monomial_le, MvPowerSeries.coeff_map,
    ← monomial_div_mul (fun l => (G l).eval₂ ι t) hH I]
  have hN : H.eval₂ ι t ^ N = H.eval₂ ι t ^ I.degree * H.eval₂ ι t ^ (N - I.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hN, eq_div_iff (mul_ne_zero (pow_ne_zero _ hH) (pow_ne_zero _ hH))]
  ring

end WeightedTruncation

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition in
theorem norm_truncation_sub_le {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (G : Fin j → P[X]) (H : P[X]) (N : ℕ) :
    ∃ W : Fin j → P[X], ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
      (ι : P →+* Q), (∀ x, ‖ι x‖ = ‖x‖) → ∀ t : Q, H.eval₂ ι t ≠ 0 → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∀ l, ‖(G l).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ) → ∀ m,
      ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt (fun l => (G l).eval₂ ι t / H.eval₂ ι t) (MvPowerSeries.map ι (β m)) -
        (W m).eval₂ ι t / H.eval₂ ι t ^ N‖ ≤ B * ρ ^ (N + 1) := by
  refine ⟨fun m => WeightedTruncation.weightedTruncation (β m) G H N, ?_⟩
  intro Q _ _ _ ι hι t hH ρ hρ0 hρ1 hG m
  have hbdd : IsBounded (MvPowerSeries.map ι (β m)) :=
    ⟨B, fun I => by rw [MvPowerSeries.coeff_map, hι]; exact hB m I⟩
  have hsum := summable_eval (a := fun l => (G l).eval₂ ι t / H.eval₂ ι t)
    (fun l => (hG l).trans_lt hρ1) hbdd
  rw [eval_eq_tsum, ← hsum.sum_add_tsum_compl (s := WeightedTruncation.leadingSupport j N),
    WeightedTruncation.leading_eq ι t (β m) G H N hH, add_sub_cancel_left]
  refine norm_tsum_le_of_le (mul_nonneg hB0 (pow_nonneg hρ0 _)) fun ⟨I, hI⟩ => ?_
  have hd : N + 1 ≤ I.degree := by
    have : ¬ I.degree ≤ N := fun h => hI (WeightedTruncation.mem_leadingSet.2 h)
    omega
  show ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m)) *
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => (G l).eval₂ ι t / H.eval₂ ι t) I‖ ≤ _
  rw [norm_mul, MvPowerSeries.coeff_map, hι]
  calc _ ≤ B * ρ ^ I.degree :=
        mul_le_mul (hB m I) (norm_monomial_le hρ0 hG I) (norm_nonneg _) hB0
    _ ≤ B * ρ ^ (N + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hd) hB0

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation
