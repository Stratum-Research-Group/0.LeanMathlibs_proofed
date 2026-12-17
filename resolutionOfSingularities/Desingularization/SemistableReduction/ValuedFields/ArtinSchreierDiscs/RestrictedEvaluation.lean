import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Overconvergence
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def evalAt (t : P) (f : PowerSeries P) : P := ∑' n, PowerSeries.coeff n f * t ^ n

lemma finite_setOf_le_norm_of_isRestricted {f : PowerSeries P} (hf : restriction f) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f‖}.Finite := by
  obtain ⟨N, hN⟩ := (hf.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  exact (Set.finite_Iio N).subset fun n hn => by
    by_contra h; exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

lemma finite_setOf_le_norm_coeff {f : PowerSeries P} (hf : restriction f) {t : P} (ht : ‖t‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f * t ^ n‖}.Finite :=
  (finite_setOf_le_norm_of_isRestricted hf hε).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, norm_mul, norm_pow] at hn ⊢
    exact hn.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

variable [CompleteSpace P]

lemma summable_eval {f : PowerSeries P} (hf : restriction f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable fun n => PowerSeries.coeff n f * t ^ n :=
  summable_of_finite_ge fun _ hε => finite_setOf_le_norm_coeff hf ht hε

lemma norm_eval_le {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B)
    {t : P} (ht : ‖t‖ ≤ 1) : ‖evalAt t f‖ ≤ B :=
  norm_tsum_le_of_le hB fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans (hf n)

lemma eval_add {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt t (f + g) = evalAt t f + evalAt t g := by
  simp only [evalAt, map_add, add_mul]; exact (summable_eval hf ht).tsum_add (summable_eval hg ht)

lemma eval_neg {f : PowerSeries P} {t : P} : evalAt t (-f) = -evalAt t f := by
  simp only [evalAt, map_neg, neg_mul, tsum_neg]

lemma eval_sub {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt t (f - g) = evalAt t f - evalAt t g := by
  rw [sub_eq_add_neg, eval_add hf (isRestricted_neg hg) ht, eval_neg, sub_eq_add_neg]

lemma eval_eq_sum_of_le {f : PowerSeries P} {N : ℕ} (hf : ∀ n, N < n → PowerSeries.coeff n f = 0) (t : P) :
    evalAt t f = ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n f * t ^ n :=
  tsum_eq_sum fun n hn => by
    rw [Finset.mem_range, not_lt] at hn; rw [hf n (by omega), zero_mul]

lemma eval_coe (F : Polynomial P) (t : P) : evalAt t (F : PowerSeries P) = F.eval t := by
  rw [eval_eq_sum_of_le (N := F.natDegree) (fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn]),
    Polynomial.eval_eq_sum_range]
  simp [Polynomial.coeff_coe]

lemma eval_C (c : P) (t : P) : evalAt t (PowerSeries.C c) = c := by
  have := eval_coe (Polynomial.C c) t
  simpa using this

lemma eval_X (t : P) : evalAt t (PowerSeries.X : PowerSeries P) = t := by
  have := eval_coe (Polynomial.X) t
  simpa using this

lemma eval_at_zero (f : PowerSeries P) : evalAt 0 f = PowerSeries.coeff 0 f := by
  rw [evalAt, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp

lemma eval_mul {f g : PowerSeries P} (hf : restriction f) (hg : restriction g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalAt t (f * g) = evalAt t f * evalAt t g := by
  set F : ℕ → P := fun n => PowerSeries.coeff n f * t ^ n with hF
  set G : ℕ → P := fun n => PowerSeries.coeff n g * t ^ n with hG
  have h1 : Summable F := summable_eval hf ht
  have h2 : Summable G := summable_eval hg ht
  have h3 : Summable fun x : ℕ × ℕ => F x.1 * G x.2 := h1.mul_of_nonarchimedean h2
  have e := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := F) (g := G) h1 h2 h3
  have e2 : ∀ K : ℕ, PowerSeries.coeff K (f * g) * t ^ K =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 * G x.2 := by
    intro K
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), pow_add]; simp only [F, G]; ring
  change ∑' K, PowerSeries.coeff K (f * g) * t ^ K = (∑' n, F n) * ∑' n, G n
  rw [e]; exact tsum_congr e2

lemma eval_one (t : P) : evalAt t (1 : PowerSeries P) = 1 := by simpa using eval_C (1 : P) t

lemma isRestricted_pow {f : PowerSeries P} (hf : restriction f) (k : ℕ) : restriction (f ^ k) := by
  induction k with
  | zero => simpa using isRestricted_one
  | succ k ih => rw [pow_succ]; exact isRestricted_mul ih hf

lemma eval_pow {f : PowerSeries P} (hf : restriction f) {t : P} (ht : ‖t‖ ≤ 1) (k : ℕ) :
    evalAt t (f ^ k) = evalAt t f ^ k := by
  induction k with
  | zero => simp [eval_one]
  | succ k ih => rw [pow_succ, pow_succ, eval_mul (isRestricted_pow hf k) hf ht, ih]

lemma eval_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries P) (hf : ∀ i ∈ S, restriction (f i)) {t : P}
    (ht : ‖t‖ ≤ 1) : evalAt t (∏ i ∈ S, f i) = ∏ i ∈ S, evalAt t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eval_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, eval_mul (hf a (Finset.mem_insert_self _ _))
      (isRestricted_prod _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma tsum_comm_of_finite {α β : Type*} (h : α → β → P)
    (hf : ∀ ε : ℝ, 0 < ε → {x : α × β | ε ≤ ‖h x.1 x.2‖}.Finite) :
    ∑' b, ∑' a, h a b = ∑' a, ∑' b, h a b :=
  Summable.tsum_comm (summable_of_finite_ge (t := Function.uncurry h) fun ε hε => by
    simpa [Function.uncurry] using hf ε hε)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma eval_monomial {X : σ → PowerSeries P} (hX : ∀ s, restriction (X s)) {t : P} (ht : ‖t‖ ≤ 1) (I : σ →₀ ℕ) :
    (I.prod fun m e => evalAt t (X m) ^ e) = evalAt t (minOrder X I) := by
  rw [monomial_eq, eval_prod _ _ (fun s _ => isRestricted_pow (hX s) _) ht, Finsupp.prod]
  exact Finset.prod_congr rfl fun s _ => (eval_pow (hX s) ht _).symm

theorem eval_subst {X : σ → PowerSeries P} (h0 : zeroSet X) (hX : ∀ s, restriction (X s)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hXb : ∀ s, bound 1 (X s) θ) {G : MvPowerSeries σ P} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ I, ‖coeff I G‖ ≤ C) {t : P} (ht : ‖t‖ ≤ 1) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt (fun s => evalAt t (X s)) G = evalAt t (subst X G) := by
  set h : (σ →₀ ℕ) → ℕ → P := fun I n => coeff I G * (PowerSeries.coeff n (minOrder X I) * t ^ n) with hh
  have hL : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt (fun s => evalAt t (X s)) G = ∑' I, ∑' n, h I n := by
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt]
    refine tsum_congr fun I => ?_
    rw [eval_monomial hX ht, evalAt, ← tsum_mul_left]
  have hR : evalAt t (subst X G) = ∑' n, ∑' I, h I n := by
    rw [evalAt]
    refine tsum_congr fun n => ?_
    rw [coeff_subst_eq_finsum h0 G n (substitution σ n) subset_rfl, Finset.sum_mul, tsum_eq_sum (s := substitution σ n)]
    · exact Finset.sum_congr rfl fun I _ => by rw [hh]; ring
    · intro I hI
      rw [mem_degreeSet, not_le] at hI
      rw [hh]; simp only; rw [coeff_monomial_eq_zero h0 hI, zero_mul, mul_zero]
  rw [hL, hR]
  refine (tsum_comm_of_finite h fun ε hε => ?_).symm
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity) hθ
  have hsub : {x : (σ →₀ ℕ) × ℕ | ε ≤ ‖h x.1 x.2‖} ⊆
      ⋃ I ∈ (substitution σ K : Set (σ →₀ ℕ)), {I} ×ˢ {n | ε / (C + 1) ≤ ‖PowerSeries.coeff n (minOrder X I)‖} := by
    rintro ⟨I, n⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    have hb : ‖h I n‖ ≤ (C + 1) * ‖PowerSeries.coeff n (minOrder X I)‖ := by
      rw [hh]; simp only [norm_mul, norm_pow]
      calc ‖coeff I G‖ * (‖PowerSeries.coeff n (minOrder X I)‖ * ‖t‖ ^ n)
          ≤ C * (‖PowerSeries.coeff n (minOrder X I)‖ * 1) := mul_le_mul (hG I)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht) (norm_nonneg _)) (by positivity) hC
        _ ≤ (C + 1) * ‖PowerSeries.coeff n (minOrder X I)‖ := by nlinarith [norm_nonneg (PowerSeries.coeff n (minOrder X I))]
    have hc : ε / (C + 1) ≤ ‖PowerSeries.coeff n (minOrder X I)‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hI : I ∈ substitution σ K := by
      rw [mem_degreeSet]
      by_contra hlt
      have h1 := bound_monomial zero_lt_one hθ0 hXb I n
      rw [one_pow, mul_one] at h1
      have := h1.trans (pow_le_pow_of_le_one hθ0 hθ.le (not_le.1 hlt).le)
      linarith
    exact Set.mem_biUnion (x := I) hI ⟨rfl, hc⟩
  refine Set.Finite.subset (Set.Finite.biUnion (substitution σ K).finite_toSet fun I _ =>
    (Set.finite_singleton I).prod (finite_setOf_le_norm_of_isRestricted (isRestricted_monomial hX I) (by positivity))) hsub

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
