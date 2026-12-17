import Desingularization.LogResolution.ContractionFlows.Overconvergence
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def evalPowerSeries (t : P) (f : PowerSeries P) : P := ∑' n, PowerSeries.coeff n f * t ^ n

lemma finite_setOf_le_norm_coeff_of_coeffTendstoZero {f : PowerSeries P} (hf : CoeffTendstoZero f) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f‖}.Finite := by
  obtain ⟨N, hN⟩ := (hf.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  exact (Set.finite_Iio N).subset fun n hn => by
    by_contra h; exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

lemma finite_setOf_le_norm_coeff_mul_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f * t ^ n‖}.Finite :=
  (finite_setOf_le_norm_coeff_of_coeffTendstoZero hf hε).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, norm_mul, norm_pow] at hn ⊢
    exact hn.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

variable [CompleteSpace P]

lemma summable_coeff_mul_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable fun n => PowerSeries.coeff n f * t ^ n :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun _ hε => finite_setOf_le_norm_coeff_mul_pow hf ht hε

lemma norm_evalPowerSeries_le {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B)
    {t : P} (ht : ‖t‖ ≤ 1) : ‖evalPowerSeries t f‖ ≤ B :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans (hf n)

lemma evalPowerSeries_add {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f + g) = evalPowerSeries t f + evalPowerSeries t g := by
  simp only [evalPowerSeries, map_add, add_mul]; exact (summable_coeff_mul_pow hf ht).tsum_add (summable_coeff_mul_pow hg ht)

lemma evalPowerSeries_neg {f : PowerSeries P} {t : P} : evalPowerSeries t (-f) = -evalPowerSeries t f := by
  simp only [evalPowerSeries, map_neg, neg_mul, tsum_neg]

lemma evalPowerSeries_sub {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f - g) = evalPowerSeries t f - evalPowerSeries t g := by
  rw [sub_eq_add_neg, evalPowerSeries_add hf (coeffTendstoZero_neg hg) ht, evalPowerSeries_neg, sub_eq_add_neg]

lemma evalPowerSeries_eq_sum_range_of_coeff_eq_zero {f : PowerSeries P} {N : ℕ} (hf : ∀ n, N < n → PowerSeries.coeff n f = 0) (t : P) :
    evalPowerSeries t f = ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n f * t ^ n :=
  tsum_eq_sum fun n hn => by
    rw [Finset.mem_range, not_lt] at hn; rw [hf n (by omega), zero_mul]

lemma evalPowerSeries_coe (F : Polynomial P) (t : P) : evalPowerSeries t (F : PowerSeries P) = F.eval t := by
  rw [evalPowerSeries_eq_sum_range_of_coeff_eq_zero (N := F.natDegree) (fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn]),
    Polynomial.eval_eq_sum_range]
  simp [Polynomial.coeff_coe]

lemma evalPowerSeries_C (c : P) (t : P) : evalPowerSeries t (PowerSeries.C c) = c := by
  have := evalPowerSeries_coe (Polynomial.C c) t
  simpa using this

lemma evalPowerSeries_X (t : P) : evalPowerSeries t (PowerSeries.X : PowerSeries P) = t := by
  have := evalPowerSeries_coe (Polynomial.X) t
  simpa using this

lemma evalPowerSeries_zero_eq_coeff_zero (f : PowerSeries P) : evalPowerSeries 0 f = PowerSeries.coeff 0 f := by
  rw [evalPowerSeries, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp

lemma evalPowerSeries_mul {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f * g) = evalPowerSeries t f * evalPowerSeries t g := by
  set F : ℕ → P := fun n => PowerSeries.coeff n f * t ^ n with hF
  set G : ℕ → P := fun n => PowerSeries.coeff n g * t ^ n with hG
  have h1 : Summable F := summable_coeff_mul_pow hf ht
  have h2 : Summable G := summable_coeff_mul_pow hg ht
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

lemma evalPowerSeries_one (t : P) : evalPowerSeries t (1 : PowerSeries P) = 1 := by simpa using evalPowerSeries_C (1 : P) t

lemma coeffTendstoZero_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) (k : ℕ) : CoeffTendstoZero (f ^ k) := by
  induction k with
  | zero => simpa using coeffTendstoZero_one
  | succ k ih => rw [pow_succ]; exact coeffTendstoZero_mul ih hf

lemma evalPowerSeries_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) (k : ℕ) :
    evalPowerSeries t (f ^ k) = evalPowerSeries t f ^ k := by
  induction k with
  | zero => simp [evalPowerSeries_one]
  | succ k ih => rw [pow_succ, pow_succ, evalPowerSeries_mul (coeffTendstoZero_pow hf k) hf ht, ih]

lemma evalPowerSeries_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries P) (hf : ∀ i ∈ S, CoeffTendstoZero (f i)) {t : P}
    (ht : ‖t‖ ≤ 1) : evalPowerSeries t (∏ i ∈ S, f i) = ∏ i ∈ S, evalPowerSeries t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [evalPowerSeries_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalPowerSeries_mul (hf a (Finset.mem_insert_self _ _))
      (coeffTendstoZero_prod _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma tsum_comm_of_finite_setOf_le_norm {α β : Type*} (h : α → β → P)
    (hf : ∀ ε : ℝ, 0 < ε → {x : α × β | ε ≤ ‖h x.1 x.2‖}.Finite) :
    ∑' b, ∑' a, h a b = ∑' a, ∑' b, h a b :=
  Summable.tsum_comm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm (t := Function.uncurry h) fun ε hε => by
    simpa [Function.uncurry] using hf ε hε)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma prod_pow_evalPowerSeries_eq_monomialOfFamily {X : σ → PowerSeries P} (hX : ∀ s, CoeffTendstoZero (X s)) {t : P} (ht : ‖t‖ ≤ 1) (I : σ →₀ ℕ) :
    (I.prod fun m e => evalPowerSeries t (X m) ^ e) = evalPowerSeries t (monomialOfFamily X I) := by
  rw [monomialOfFamily_eq_prod_pow, evalPowerSeries_prod _ _ (fun s _ => coeffTendstoZero_pow (hX s) _) ht, Finsupp.prod]
  exact Finset.prod_congr rfl fun s _ => (evalPowerSeries_pow (hX s) ht _).symm

theorem evalTsum_evalPowerSeries_eq_evalPowerSeries_subst {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X) (hX : ∀ s, CoeffTendstoZero (X s)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hXb : ∀ s, WeightedCoeffBounded 1 (X s) θ) {G : MvPowerSeries σ P} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ I, ‖coeff I G‖ ≤ C) {t : P} (ht : ‖t‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => evalPowerSeries t (X s)) G = evalPowerSeries t (subst X G) := by
  set h : (σ →₀ ℕ) → ℕ → P := fun I n => coeff I G * (PowerSeries.coeff n (monomialOfFamily X I) * t ^ n) with hh
  have hL : Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => evalPowerSeries t (X s)) G = ∑' I, ∑' n, h I n := by
    rw [Desingularization.NonarchimedeanAnalysis.evalTsum]
    refine tsum_congr fun I => ?_
    rw [prod_pow_evalPowerSeries_eq_monomialOfFamily hX ht, evalPowerSeries, ← tsum_mul_left]
  have hR : evalPowerSeries t (subst X G) = ∑' n, ∑' I, h I n := by
    rw [evalPowerSeries]
    refine tsum_congr fun n => ?_
    rw [coeff_subst_eq_sum_of_subset h0 G n (multiIndicesDegreeLe σ n) subset_rfl, Finset.sum_mul, tsum_eq_sum (s := multiIndicesDegreeLe σ n)]
    · exact Finset.sum_congr rfl fun I _ => by rw [hh]; ring
    · intro I hI
      rw [mem_multiIndicesDegreeLe, not_le] at hI
      rw [hh]; simp only; rw [coeff_monomialOfFamily_eq_zero_of_lt_degree h0 hI, zero_mul, mul_zero]
  rw [hL, hR]
  refine (tsum_comm_of_finite_setOf_le_norm h fun ε hε => ?_).symm
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity) hθ
  have hsub : {x : (σ →₀ ℕ) × ℕ | ε ≤ ‖h x.1 x.2‖} ⊆
      ⋃ I ∈ (multiIndicesDegreeLe σ K : Set (σ →₀ ℕ)), {I} ×ˢ {n | ε / (C + 1) ≤ ‖PowerSeries.coeff n (monomialOfFamily X I)‖} := by
    rintro ⟨I, n⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    have hb : ‖h I n‖ ≤ (C + 1) * ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by
      rw [hh]; simp only [norm_mul, norm_pow]
      calc ‖coeff I G‖ * (‖PowerSeries.coeff n (monomialOfFamily X I)‖ * ‖t‖ ^ n)
          ≤ C * (‖PowerSeries.coeff n (monomialOfFamily X I)‖ * 1) := mul_le_mul (hG I)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht) (norm_nonneg _)) (by positivity) hC
        _ ≤ (C + 1) * ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by nlinarith [norm_nonneg (PowerSeries.coeff n (monomialOfFamily X I))]
    have hc : ε / (C + 1) ≤ ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hI : I ∈ multiIndicesDegreeLe σ K := by
      rw [mem_multiIndicesDegreeLe]
      by_contra hlt
      have h1 := weightedCoeffBounded_monomialOfFamily zero_lt_one hθ0 hXb I n
      rw [one_pow, mul_one] at h1
      have := h1.trans (pow_le_pow_of_le_one hθ0 hθ.le (not_le.1 hlt).le)
      linarith
    exact Set.mem_biUnion (x := I) hI ⟨rfl, hc⟩
  refine Set.Finite.subset (Set.Finite.biUnion (multiIndicesDegreeLe σ K).finite_toSet fun I _ =>
    (Set.finite_singleton I).prod (finite_setOf_le_norm_coeff_of_coeffTendstoZero (coeffTendstoZero_monomialOfFamily hX I) (by positivity))) hsub

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
