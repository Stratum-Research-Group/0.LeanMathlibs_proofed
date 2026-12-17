import Desingularization.LogResolution.ContractionFlows.EvalAtPoint
import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def natEquivUnitFinsupp : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)).symm

lemma natEquivUnitFinsupp_apply (n : ℕ) : natEquivUnitFinsupp n () = n := by simp [natEquivUnitFinsupp]

lemma coeff_natEquivUnitFinsupp_mul_monomialEval (T₀ : Q) (h : PowerSeries Q) (n : ℕ) :
    coeff (natEquivUnitFinsupp n) h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) (natEquivUnitFinsupp n) = PowerSeries.coeff n h * T₀ ^ n := by
  rw [coeff_unit_eq_powerSeries_coeff, monomialEval_unit, natEquivUnitFinsupp_apply]

lemma summable_and_evalAtPoint_eq_tsum {T₀ : Q} (hT : ‖T₀‖ < 1) {h : PowerSeries Q} (hh : CoeffNormLeOne h) :
    Summable (fun n => PowerSeries.coeff n h * T₀ ^ n) ∧
      evalAtPoint T₀ h = ∑' n, PowerSeries.coeff n h * T₀ ^ n := by
  have hs : Summable (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) I) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (fun _ => hT) (f := h) ⟨1, hh⟩
  have e : (fun n => PowerSeries.coeff n h * T₀ ^ n) =
      (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) I) ∘ natEquivUnitFinsupp :=
    funext fun n => (coeff_natEquivUnitFinsupp_mul_monomialEval T₀ h n).symm
  refine ⟨e ▸ (natEquivUnitFinsupp.summable_iff).2 hs, ?_⟩
  rw [evalAtPoint, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, e, Function.comp_def, Equiv.tsum_eq natEquivUnitFinsupp (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval _ I)]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem exists_norm_coeff_mul_pow_le_norm_evalAtPoint {k : Type u} [Field k] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {f : PowerSeries Q}
    (hf : CoeffNormLeOne f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    ∃ T₀ : Q, ‖T₀‖ ≤ r ∧ ‖PowerSeries.coeff d f‖ * r ^ d ≤ ‖evalAtPoint T₀ f‖ := by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hQ
  set a : ℕ → ℝ := fun e => ‖PowerSeries.coeff e f‖ * r ^ e with ha
  have hc1 : ∀ e, ‖PowerSeries.coeff e f‖ ≤ 1 := fun e => by
    simpa [coeff_unit_eq_powerSeries_coeff] using hf (Finsupp.single () e)
  by_cases had : a d = 0
  · refine ⟨0, by rw [norm_zero]; exact hr0.le, ?_⟩
    show a d ≤ _
    rw [had]; exact norm_nonneg _
  have hadpos : 0 < a d := lt_of_le_of_ne (by positivity) (Ne.symm had)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hadpos hr1
  set N := n + d with hNdef
  have hN : r ^ (N + 1) < a d :=
    (pow_le_pow_of_le_one hr0.le hr1.le (by omega : n ≤ N + 1)).trans_lt hn
  have hdN : d ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  obtain ⟨es, hes, hmax⟩ := (Finset.range (N + 1)).exists_max_image a ⟨d, hdN⟩
  have hMpos : 0 < a es := hadpos.trans_le (hmax d hdN)
  obtain ⟨π, hπ⟩ := hQ.onto r hr0.le
  set K : Q := PowerSeries.coeff es f * π ^ es with hKdef
  have hK : ‖K‖ = a es := by rw [hKdef, norm_mul, norm_pow, hπ]
  have hK0 : K ≠ 0 := fun h => by rw [h, norm_zero] at hK; linarith
  let P : MvPolynomial Unit Q := ∑ e ∈ Finset.range (N + 1),
    MvPolynomial.monomial (Finsupp.single () e) (PowerSeries.coeff e f * π ^ e / K)
  have hPc : ∀ I, P.coeff I = ∑ e ∈ Finset.range (N + 1),
      if Finsupp.single () e = I then PowerSeries.coeff e f * π ^ e / K else 0 := by
    intro I; simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hterm : ∀ e ∈ Finset.range (N + 1), ‖PowerSeries.coeff e f * π ^ e / K‖ ≤ 1 := by
    intro e he
    rw [norm_div, norm_mul, norm_pow, hπ, hK, div_le_one hMpos]; exact hmax e he
  have hP1 : ∀ I, ‖P.coeff I‖ ≤ 1 := by
    intro I; rw [hPc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun e he => ?_
    split_ifs
    · exact hterm e he
    · simp
  have hPs : ‖P.coeff (Finsupp.single () es)‖ = 1 := by
    rw [hPc, Finset.sum_eq_single es
      (fun b _ hb => if_neg (fun h => hb (Finsupp.single_injective () h)))
      (fun h => absurd hes h), if_pos rfl, div_self hK0, norm_one]
  obtain ⟨z, hz, hzP⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one P hP1 hPs
  have hTr : ‖π * z ()‖ ≤ r := by
    rw [norm_mul, hπ]; exact mul_le_of_le_one_right hr0.le (hz ())
  refine ⟨π * z (), hTr, ?_⟩
  set T₀ := π * z () with hT₀
  have hT : ‖T₀‖ < 1 := hTr.trans_lt hr1
  obtain ⟨hsum, hev⟩ := summable_and_evalAtPoint_eq_tsum hT hf
  rw [hev, ← hsum.sum_add_tsum_nat_add (N + 1)]
  have hfin : ∑ i ∈ Finset.range (N + 1), PowerSeries.coeff i f * T₀ ^ i =
      K * MvPolynomial.eval z P := by
    simp only [P, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.prod_single_index (h := fun n e => z n ^ e) (pow_zero _), hT₀, mul_pow]
    field_simp
  have htail : ‖∑' i, PowerSeries.coeff (i + (N + 1)) f * T₀ ^ (i + (N + 1))‖ ≤ r ^ (N + 1) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun i => ?_
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff (i + (N + 1)) f‖ * ‖T₀‖ ^ (i + (N + 1)) ≤ 1 * r ^ (i + (N + 1)) :=
          mul_le_mul (hc1 _) (pow_le_pow_left₀ (norm_nonneg _) hTr _) (by positivity) zero_le_one
      _ ≤ r ^ (N + 1) := by
          rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hNormMulEval : ‖K * MvPolynomial.eval z P‖ = a es := by rw [norm_mul, hzP, mul_one, hK]
  rw [hfin]
  have hlt : ‖∑' i, PowerSeries.coeff (i + (N + 1)) f * T₀ ^ (i + (N + 1))‖ <
      ‖K * MvPolynomial.eval z P‖ := by
    rw [hNormMulEval]; linarith [hmax d hdN]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hNormMulEval]
  exact hmax d hdN

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
