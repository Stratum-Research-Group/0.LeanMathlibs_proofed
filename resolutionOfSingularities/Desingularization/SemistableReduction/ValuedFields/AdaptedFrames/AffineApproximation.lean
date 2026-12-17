import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalSpan
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma affine_approx (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : AffineChart K' C a)
    (x : P) (hx : x ∈ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset (Fin r →₀ ℕ)) (c : (Fin r →₀ ℕ) → P), (∀ K, c K ∈ K' ∧ ‖c K‖ ≤ ‖x‖) ∧
      ‖x - ∑ K ∈ F, c K * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K‖ ≤ ε := by
  obtain ⟨c, hres, hco, hev⟩ := haff.2.2.2 x hx
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => (haff.1 m).2
  have htle : ∀ K, ‖coeff K c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K‖ ≤ ‖coeff K c‖ := by
    intro K
    have hm := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_monomial_le zero_le_one ha1 K
    rw [one_pow] at hm
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hm
  have hsum : Summable (fun K => coeff K c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K) := summable_of_finite_ge fun ε' hε' =>
    (hres ε' hε').subset fun K hK => le_trans hK (htle K)
  refine ⟨(hres ε hε).toFinset, fun K => coeff K c, hco, ?_⟩
  rw [← hev, eval_eq_tsum, ← hsum.sum_add_tsum_compl (s := (hres ε hε).toFinset), add_sub_cancel_left]
  refine norm_tsum_le_of_le hε.le fun K => (htle K).trans ?_
  have hK := K.2
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    not_le] at hK
  exact hK.le

lemma monomial_split {p : ℕ} (hp : 0 < p) {r : ℕ} (a : Fin r → P) (K : Fin r →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p)) *
      (∏ ν, a ν ^ (K ν / p)) ^ p := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ _).symm
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

def approximation (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (ε : ℝ) (x : P) : Prop :=
  ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧ ‖x - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * d I ^ p‖ ≤ ε

variable {A : Subring P} {s : ℕ} {z : Fin s → P} {ε : ℝ}

lemma approx_add {x y : P} (hx : approximation p A z ε x) (hy : approximation p A z ε y) : approximation p A z ε (x + y) := by
  obtain ⟨d, hd, hdx⟩ := hx
  obtain ⟨d', hd', hdy⟩ := hy
  refine ⟨d + d', fun I => ⟨A.add_mem (hd I).1 (hd' I).1,
    (norm_add _ _).trans (max_le (hd I).2 (hd' I).2)⟩, ?_⟩
  have heq : x + y - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * (d + d') I ^ p =
      (x - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * d I ^ p) + (y - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * d' I ^ p) := by
    simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]
    ring
  rw [heq]
  exact (norm_add _ _).trans (max_le hdx hdy)

lemma approx_small {x : P} (hx : ‖x‖ ≤ ε) : approximation p A z ε x := by
  refine ⟨0, fun I => ⟨A.zero_mem, by simp⟩, ?_⟩
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hx

lemma approx_mul_p (hε : 0 ≤ ε) {x : P} (hx : approximation p A z ε x) (w : P) (hw : w ∈ A) (hw1 : ‖w‖ ≤ 1) :
    approximation p A z ε (x * w ^ p) := by
  obtain ⟨d, hd, hdx⟩ := hx
  refine ⟨fun I => d I * w, fun I => ⟨A.mul_mem (hd I).1 hw, by
    rw [norm_mul]
    exact mul_le_one₀ (hd I).2 (norm_nonneg _) hw1⟩, ?_⟩
  have heq : x * w ^ p - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * (d I * w) ^ p = (x - ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial z I * d I ^ p) * w ^ p := by
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [heq, norm_mul, norm_pow]
  calc _ ≤ ε * 1 := mul_le_mul hdx (pow_le_one₀ (norm_nonneg _) hw1) (by positivity) hε
    _ = ε := mul_one ε

lemma approx_sum (hε : 0 ≤ ε) {ι : Type*} (t : Finset ι) (g : ι → P) (h : ∀ i ∈ t, approximation p A z ε (g i)) :
    approximation p A z ε (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact approx_small (by simpa using hε)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact approx_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LogarithmicDerivation
