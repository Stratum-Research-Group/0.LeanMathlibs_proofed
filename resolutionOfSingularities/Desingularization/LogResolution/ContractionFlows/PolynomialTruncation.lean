import Desingularization.LogResolution.ContractionFlows.PolynomialClosure
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

namespace TruncatedNumerator
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def degreeLeExponents (j N : ℕ) : Finset (Fin j →₀ ℕ) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset

lemma mem_degreeLeExponents {N : ℕ} {I : Fin j →₀ ℕ} : I ∈ degreeLeExponents j N ↔ I.degree ≤ N := by
  simp [degreeLeExponents]

noncomputable def monomialIn (G : Fin j → P[X]) (I : Fin j →₀ ℕ) : P[X] := I.prod fun l e => G l ^ e

noncomputable def truncNumerator (β : MvPowerSeries (Fin j) P) (G : Fin j → P[X]) (H : P[X]) (N : ℕ) : P[X] :=
  ∑ I ∈ degreeLeExponents j N, Polynomial.C (MvPowerSeries.coeff I β) * monomialIn G I * H ^ (N - I.degree)

variable {Q : Type u} [NormedField Q]

lemma eval₂_monomialIn (ι : P →+* Q) (t : Q) (G : Fin j → P[X]) (I : Fin j →₀ ℕ) :
    (monomialIn G I).eval₂ ι t = I.prod fun l e => (G l).eval₂ ι t ^ e := by
  simp [monomialIn, Finsupp.prod, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow]

lemma monomialEval_div_mul_pow_degree (g : Fin j → Q) {h : Q} (hh : h ≠ 0) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => g l / h) I * h ^ I.degree = I.prod fun l e => g l ^ e := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← mul_pow, div_mul_cancel₀ _ hh]

lemma sum_degreeLeExponents_eq_truncNumerator_div (ι : P →+* Q) (t : Q) (β : MvPowerSeries (Fin j) P) (G : Fin j → P[X]) (H : P[X])
    (N : ℕ) (hH : H.eval₂ ι t ≠ 0) :
    ∑ I ∈ degreeLeExponents j N, MvPowerSeries.coeff I (MvPowerSeries.map ι β) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => (G l).eval₂ ι t / H.eval₂ ι t) I =
    (truncNumerator β G H N).eval₂ ι t / H.eval₂ ι t ^ N := by
  rw [truncNumerator, Polynomial.eval₂_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hd := mem_degreeLeExponents.1 hI
  rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_monomialIn, MvPowerSeries.coeff_map,
    ← monomialEval_div_mul_pow_degree (fun l => (G l).eval₂ ι t) hH I]
  have hN : H.eval₂ ι t ^ N = H.eval₂ ι t ^ I.degree * H.eval₂ ι t ^ (N - I.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hN, eq_div_iff (mul_ne_zero (pow_ne_zero _ hH) (pow_ne_zero _ hH))]
  ring

end TruncatedNumerator

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition in
theorem exists_polynomial_truncation_norm_sub_le {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (G : Fin j → P[X]) (H : P[X]) (N : ℕ) :
    ∃ W : Fin j → P[X], ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
      (ι : P →+* Q), (∀ x, ‖ι x‖ = ‖x‖) → ∀ t : Q, H.eval₂ ι t ≠ 0 → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∀ l, ‖(G l).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ) → ∀ m,
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι t / H.eval₂ ι t) (MvPowerSeries.map ι (β m)) -
        (W m).eval₂ ι t / H.eval₂ ι t ^ N‖ ≤ B * ρ ^ (N + 1) := by
  refine ⟨fun m => TruncatedNumerator.truncNumerator (β m) G H N, ?_⟩
  intro Q _ _ _ ι hι t hH ρ hρ0 hρ1 hG m
  have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.map ι (β m)) :=
    ⟨B, fun I => by rw [MvPowerSeries.coeff_map, hι]; exact hB m I⟩
  have hsum := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (a := fun l => (G l).eval₂ ι t / H.eval₂ ι t)
    (fun l => (hG l).trans_lt hρ1) hbdd
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := TruncatedNumerator.degreeLeExponents j N),
    TruncatedNumerator.sum_degreeLeExponents_eq_truncNumerator_div ι t (β m) G H N hH, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hB0 (pow_nonneg hρ0 _)) fun ⟨I, hI⟩ => ?_
  have hd : N + 1 ≤ I.degree := by
    have : ¬ I.degree ≤ N := fun h => hI (TruncatedNumerator.mem_degreeLeExponents.2 h)
    omega
  show ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m)) *
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => (G l).eval₂ ι t / H.eval₂ ι t) I‖ ≤ _
  rw [norm_mul, MvPowerSeries.coeff_map, hι]
  calc _ ≤ B * ρ ^ I.degree :=
        mul_le_mul (hB m I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hG I) (norm_nonneg _) hB0
    _ ≤ B * ρ ^ (N + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hd) hB0

end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
