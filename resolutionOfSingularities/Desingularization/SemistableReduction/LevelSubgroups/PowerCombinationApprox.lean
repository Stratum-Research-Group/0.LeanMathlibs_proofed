import Desingularization.SemistableReduction.LevelSubgroups.PBasisExpansions
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_monomial_approx_of_isAffinoidPresentation (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : IsAffinoidPresentation K' C a)
    (x : P) (hx : x ∈ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset (Fin r →₀ ℕ)) (c : (Fin r →₀ ℕ) → P), (∀ K, c K ∈ K' ∧ ‖c K‖ ≤ ‖x‖) ∧
      ‖x - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ε := by
  obtain ⟨c, hres, hco, hev⟩ := haff.2.2.2 x hx
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => (haff.1 m).2
  have htle : ∀ K, ‖coeff K c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ‖coeff K c‖ := by
    intro K
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha1 K
    rw [one_pow] at this
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) this
  have hsum : Summable (fun K => coeff K c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε' hε' =>
    (hres ε' hε').subset fun K hK => le_trans hK (htle K)
  refine ⟨(hres ε hε).toFinset, fun K => coeff K c, hco, ?_⟩
  rw [← hev, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := (hres ε hε).toFinset), add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hε.le fun K => (htle K).trans ?_
  have := K.2
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    not_le] at this
  exact this.le

lemma monomial_eq_basisMonomial_mul_pow {p : ℕ} (hp : 0 < p) {r : ℕ} (a : Fin r → P) (K : Fin r →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K = basisMonomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p)) *
      (∏ ν, a ν ^ (K ν / p)) ^ p := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), basisMonomial, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ _).symm
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

def IsPowerCombinationApprox (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (ε : ℝ) (x : P) : Prop :=
  ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧ ‖x - ∑ I, basisMonomial z I * d I ^ p‖ ≤ ε

variable {A : Subring P} {s : ℕ} {z : Fin s → P} {ε : ℝ}

lemma isPowerCombinationApprox_add {x y : P} (hx : IsPowerCombinationApprox p A z ε x) (hy : IsPowerCombinationApprox p A z ε y) : IsPowerCombinationApprox p A z ε (x + y) := by
  obtain ⟨d, hd, hdx⟩ := hx
  obtain ⟨d', hd', hdy⟩ := hy
  refine ⟨d + d', fun I => ⟨A.add_mem (hd I).1 (hd' I).1,
    (norm_add_le_max _ _).trans (max_le (hd I).2 (hd' I).2)⟩, ?_⟩
  have : x + y - ∑ I, basisMonomial z I * (d + d') I ^ p =
      (x - ∑ I, basisMonomial z I * d I ^ p) + (y - ∑ I, basisMonomial z I * d' I ^ p) := by
    simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]; ring
  rw [this]; exact (norm_add_le_max _ _).trans (max_le hdx hdy)

lemma isPowerCombinationApprox_of_norm_le {x : P} (hx : ‖x‖ ≤ ε) : IsPowerCombinationApprox p A z ε x := by
  refine ⟨0, fun I => ⟨A.zero_mem, by simp⟩, ?_⟩
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hx

lemma isPowerCombinationApprox_mul_pow (hε : 0 ≤ ε) {x : P} (hx : IsPowerCombinationApprox p A z ε x) (w : P) (hw : w ∈ A) (hw1 : ‖w‖ ≤ 1) :
    IsPowerCombinationApprox p A z ε (x * w ^ p) := by
  obtain ⟨d, hd, hdx⟩ := hx
  refine ⟨fun I => d I * w, fun I => ⟨A.mul_mem (hd I).1 hw, by
    rw [norm_mul]; exact mul_le_one₀ (hd I).2 (norm_nonneg _) hw1⟩, ?_⟩
  have : x * w ^ p - ∑ I, basisMonomial z I * (d I * w) ^ p = (x - ∑ I, basisMonomial z I * d I ^ p) * w ^ p := by
    rw [sub_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun I _ => ?_; ring
  rw [this, norm_mul, norm_pow]
  calc _ ≤ ε * 1 := mul_le_mul hdx (pow_le_one₀ (norm_nonneg _) hw1) (by positivity) hε
    _ = ε := mul_one ε

lemma isPowerCombinationApprox_sum (hε : 0 ≤ ε) {ι : Type*} (t : Finset ι) (g : ι → P) (h : ∀ i ∈ t, IsPowerCombinationApprox p A z ε (g i)) :
    IsPowerCombinationApprox p A z ε (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact isPowerCombinationApprox_of_norm_le (by simpa using hε)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact isPowerCombinationApprox_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
