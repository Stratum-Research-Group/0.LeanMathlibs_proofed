import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.FunctorialResolution.SmoothPairIndependence.GoodPoints
import Desingularization.FunctorialResolution.SmoothPairIndependence.EvaluationNorms
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FractionRingDiagonal
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

section

variable {κ : Type u} [Field κ]

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → HahnRing κ) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, hahnNorm (f i) < r) : hahnNorm (∑ i ∈ s, f i) < r :=
  Finset.sum_induction f (fun x => hahnNorm x < r) (fun a b ha hb => (HahnNorm.hahnNorm_add_le_max a b).trans_lt (max_lt ha hb))
    (by rw [HahnNorm.hahnNorm_zero]; exact hr) h

lemma exists_unit_mul_of_norm_eq {a b : HahnRing κ} (hb : b ≠ 0) (h : hahnNorm a = hahnNorm b) : ∃ u : (HahnRing κ)ˣ, a = u * b := by
  obtain ⟨c, rfl⟩ := (HahnNorm.dvd_iff_hahnNorm_le hb).2 h.le
  have hb' : hahnNorm b ≠ 0 := fun h0 => hb (HahnNorm.hahnNorm_eq_zero_iff.1 h0)
  have hc : hahnNorm c = 1 := by
    have h2 : hahnNorm b * hahnNorm c = hahnNorm b * 1 := by rw [mul_one, ← HahnNorm.hahnNorm_mul]; exact h
    exact mul_left_cancel₀ hb' h2
  obtain ⟨u, hu⟩ := HahnNorm.isUnit_iff_hahnNorm_eq_one.2 hc
  exact ⟨u, by rw [hu, mul_comm]⟩

variable {B : Type u} [CommRing B] (g : B →+* HahnRing κ)

private lemma norm_bound_mul {I J : Ideal B} {r s : ℝ} (hI : ∀ b ∈ I, hahnNorm (g b) ≤ r)
    (hJ : ∀ b ∈ J, hahnNorm (g b) ≤ s) : ∀ b ∈ I * J, hahnNorm (g b) ≤ r * s := by
  have hr : 0 ≤ r := by simpa [HahnNorm.hahnNorm_zero] using hI 0 I.zero_mem
  intro b hb
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro x hx y hy
    rw [map_mul, HahnNorm.hahnNorm_mul]
    exact mul_le_mul (hI x hx) (hJ y hy) (HahnNorm.hahnNorm_nonneg _) hr
  · intro x y hx hy
    rw [map_add]; exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)

private lemma norm_bound_pow {I : Ideal B} {r : ℝ} (hI : ∀ b ∈ I, hahnNorm (g b) ≤ r) :
    ∀ n : ℕ, ∀ b ∈ I ^ n, hahnNorm (g b) ≤ r ^ n := by
  intro n
  induction n with
  | zero => intro b _; rw [pow_zero]; exact HahnNorm.hahnNorm_le_one _
  | succ n ih => rw [pow_succ, pow_succ]; exact norm_bound_mul g ih hI

lemma exists_generator_of_max_norm {A : Type u} [CommRing A] {F : Type*} [FunLike F A B] [RingHomClass F A B] (a : F) (J : Ideal A)
    (hJ : J.FG) : ∃ γ ∈ J, ∀ b ∈ J.map a, hahnNorm (g b) ≤ hahnNorm (g (a γ)) := by
  classical
  obtain ⟨s, hs⟩ := hJ
  obtain ⟨γ, hγs, hmax⟩ := (insert 0 s).exists_max_image (fun x => hahnNorm (g (a x))) (Finset.insert_nonempty 0 s)
  have hspan : Ideal.span ((insert 0 s : Finset A) : Set A) = J := by
    rw [Finset.coe_insert, Ideal.span_insert_zero]; exact hs
  refine ⟨γ, hspan ▸ Ideal.subset_span hγs, ?_⟩
  intro b hb
  rw [← hspan, Ideal.map_span] at hb
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hmax y hy
  | zero => rw [map_zero, HahnNorm.hahnNorm_zero]; exact HahnNorm.hahnNorm_nonneg _
  | add x y _ _ hx hy => rw [map_add]; exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
    exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans hx

end

section

variable {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]

private lemma isIntegral_of_integralOverIdeal {I : Ideal B} {z : KB} (h : IsIntegralOverIdeal I z) : IsIntegral B z := by
  obtain ⟨n, a, -, he⟩ := h
  refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (a (i + 1)) * Polynomial.X ^ (n - i), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (show n - i < n + 1 by omega))
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    exact he

private lemma integralOverIdeal_map {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) (φ : K →+* KB) (hφ : ∀ b : A, φ (algebraMap A K b) = algebraMap B KB (f b))
    (I : Ideal A) (x : K) (h : IsIntegralOverIdeal I x) : IsIntegralOverIdeal (I.map f) (φ x) := by
  obtain ⟨n, a, ha, he⟩ := h
  refine ⟨n, fun i => f (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem f (ha i)
  · have := congrArg φ he
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, hφ] at this
    exact this

private lemma integralOverIdeal_of_mem {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {I : Ideal A} {a : A} (ha : a ∈ I) :
    IsIntegralOverIdeal (K := K) I (algebraMap A K a) := by
  classical
  refine ⟨0, fun i => if i = 1 then -a else 0, fun i => ?_, ?_⟩
  · show (if i = 1 then -a else 0) ∈ I ^ i
    split_ifs with h
    · subst h; rw [pow_one]; exact I.neg_mem ha
    · exact zero_mem _
  · simp

variable {κ : Type u} [Field κ]

private lemma dvd_of_integralOverIdeal (Dv : Subalgebra B KB) (η : Dv →+* HahnRing κ) {I : Ideal B} {N : HahnRing κ} (hN : N ≠ 0)
    (hI : ∀ b ∈ I, hahnNorm (η (algebraMap B Dv b)) ≤ hahnNorm N) (z : Dv) (hz : IsIntegralOverIdeal I (z : KB)) : N ∣ η z := by
  obtain ⟨n, a, ha, he⟩ := hz
  have hpow := norm_bound_pow (η.comp (algebraMap B Dv)) hI
  have heD : z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap B Dv (a (i + 1)) * z ^ (n - i) = 0 := by
    apply Subtype.val_injective
    have h1 : Dv.val (z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap B Dv (a (i + 1)) * z ^ (n - i)) =
        Dv.val 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, AlgHom.commutes]
      exact he
    exact h1
  have hX := congrArg η heD
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hX
  rw [HahnNorm.dvd_iff_hahnNorm_le hN]
  by_contra hlt
  push Not at hlt
  have hN0 : 0 ≤ hahnNorm N := HahnNorm.hahnNorm_nonneg _
  have hXpos : 0 < hahnNorm (η z) := hN0.trans_lt hlt
  have hsum : hahnNorm (∑ i ∈ Finset.range (n + 1), η (algebraMap B Dv (a (i + 1))) * η z ^ (n - i)) <
      hahnNorm (η z) ^ (n + 1) := by
    apply norm_sum_lt _ _ (pow_pos hXpos _)
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [HahnNorm.hahnNorm_mul, evaluationNorm_pow]
    calc hahnNorm (η (algebraMap B Dv (a (i + 1)))) * hahnNorm (η z) ^ (n - i)
        ≤ hahnNorm N ^ (i + 1) * hahnNorm (η z) ^ (n - i) :=
          mul_le_mul_of_nonneg_right (hpow (i + 1) _ (ha (i + 1))) (pow_nonneg (HahnNorm.hahnNorm_nonneg _) _)
      _ < hahnNorm (η z) ^ (i + 1) * hahnNorm (η z) ^ (n - i) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hN0 (Nat.succ_ne_zero i)) (pow_pos hXpos _)
      _ ≤ hahnNorm (η z) ^ (n + 1) := by
          rw [← pow_add]
          exact le_of_eq (by congr 1; omega)
  have heq := eq_neg_of_add_eq_zero_left hX
  have h2 := congrArg hahnNorm heq
  rw [HahnNorm.hahnNorm_neg, evaluationNorm_pow] at h2
  linarith

private lemma exists_mem_dvd_of_integralOverIdeal (Dv : Subalgebra B KB) (hDic : ∀ z : KB, IsIntegral Dv z → z ∈ Dv) (η : Dv →+* HahnRing κ)
    {I : Ideal B} {N : HahnRing κ} (hN : N ≠ 0) (hI : ∀ b ∈ I, hahnNorm (η (algebraMap B Dv b)) ≤ hahnNorm N) (z : KB)
    (hz : IsIntegralOverIdeal I z) : ∃ hz' : z ∈ Dv, N ∣ η ⟨z, hz'⟩ := by
  have hzD : z ∈ Dv := hDic z (IsIntegral.tower_top (isIntegral_of_integralOverIdeal hz))
  exact ⟨hzD, dvd_of_integralOverIdeal Dv η hN hI ⟨z, hzD⟩ hz⟩

end

section

open Desingularization.FunctorialResolution.NormalizedChartIdeals Desingularization.FunctorialResolution.ChainConstruction

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma adjoin_ratios_le_normalizedBlowup (X G : Set K) (g : K) :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ integralClosureOfBlowupAlgebra X G g := by
  intro x hx
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (A := K)
    (x := ⟨x, hx⟩)

lemma mem_normalizedBlowup_of_isIntegral (X G : Set K) (g : K) {y : K} (hy : IsIntegral (integralClosureOfBlowupAlgebra (A := A) X G g) y) :
    y ∈ integralClosureOfBlowupAlgebra (A := A) X G g := by
  have h1 : IsIntegral (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K) y :=
    Desingularization.FunctorialResolution.NormalizedBlowupCharts.isIntegral_of_subset (E := integralClosureOfBlowupAlgebra (A := A) X G g) (fun x hx => hx) hy
  have h2 : y ∈ integralClosure (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K) K :=
    h1
  rw [integralClosure_idem] at h2
  obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 h2
  exact z.2

lemma pow_mem_reesDegree_nsmul (Q : BigradedData A K) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (n : ℕ) : x ^ n ∈ Q.piece (n • ν) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; exact Q.one_mem_piece
  | succ n ih => rw [pow_succ, succ_nsmul]; exact Q.mul_mem_piece _ _ _ _ ih hx

variable [IsLocalization (nonZeroDivisors A) K]

private lemma isUnit_of_mem_nonZeroDivisors_localization (A : Type u) {K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x := by
  obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors A) x
  simp only at hxs
  have hs : IsUnit (algebraMap A K s) := IsLocalization.map_units K s
  have ha : a ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    have h1 : algebraMap A K b * x = 0 := by
      apply (hs.mul_left_eq_zero).mp
      rw [mul_assoc, hxs, ← map_mul, hb, map_zero]
    have h2 := (mem_nonZeroDivisors_iff_right.mp hx) _ h1
    exact IsLocalization.injective K (le_refl (nonZeroDivisors A)) (by rw [h2, map_zero])
  have hu : IsUnit (x * algebraMap A K s) := by
    rw [hxs]; exact IsLocalization.map_units K (⟨a, ha⟩ : nonZeroDivisors A)
  exact (IsUnit.mul_iff.mp hu).1

private lemma exists_reesDegree_of_mem_chain {𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) (C : ChartChain A K)
    (h1 : Ideal.span (Set.range C.firstGenerator) = 𝔠 * (𝔠 * IS)) (i : Fin C.numFirstCharts) (hnz : C.firstGenerator i ∈ nonZeroDivisors A)
    {y : K} (hy : y ∈ C.firstChart i) : ∃ (k : ℕ) (x : K), x ∈ Q.piece (k, k) ∧ y * algebraMap A K (C.firstGenerator i) ^ k = x := by
  have hy' : y ∈ centerChart (K := K) C.firstGenerator (C.firstGenerator i) := hy
  have hcb : C.firstGenerator i ∈ 𝔠 * (𝔠 * IS) := by rw [← h1]; exact Ideal.subset_span ⟨i, rfl⟩
  rw [mem_blowupChartAlgebra_iff C.firstGenerator _ h1 hnz, Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' _ _ hcb] at hy'
  obtain ⟨k, x, hx, hyx⟩ := hy'
  refine ⟨k, x, (mem_diagonal_iff_integralOver_pow hR k x).2 hx, ?_⟩
  have := congrArg (awayToFraction (K := K) (C.firstGenerator i) hnz) hyx
  rw [_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.toFractionRing_algebraMap, toFractionRing_algebraMap_mul_invSelf_pow] at this
  rw [this, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ (_root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.isUnit_algebraMap_of_mem_nonZeroDivisors hnz), one_pow, mul_one]

private lemma exists_pow_mul_mem_chain (C : ChartChain A K) (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (hg : C.secondGenerator i l ∈ C.firstChart i)
    (hnn : ∀ m, C.secondGenerator i m ∈ C.firstChart i) (hgu : IsUnit (C.secondGenerator i l)) {f : K} (hf : f ∈ C.secondChart i l) :
    ∃ N : ℕ, C.secondGenerator i l ^ N * f ∈ C.firstChart i := by
  have hE : ∀ y ∈ Algebra.adjoin A ((C.firstChart i : Set K) ∪
      (fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i)), ∃ n : ℕ, C.secondGenerator i l ^ n * y ∈ C.firstChart i := by
    intro y hy
    have hle : Algebra.adjoin A ((C.firstChart i : Set K) ∪
        (fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i)) ≤ Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (C.firstChart i) hg := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨_, ⟨m, rfl⟩, rfl⟩)
      · exact Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra _ hg hz
      · refine ⟨1, ?_⟩
        rw [pow_one, show C.secondGenerator i l * (C.secondGenerator i m * Ring.inverse (C.secondGenerator i l)) =
          C.secondGenerator i m * (C.secondGenerator i l * Ring.inverse (C.secondGenerator i l)) by ring, Ring.mul_inverse_cancel _ hgu, mul_one]
        exact hnn m
    exact hle hy
  obtain ⟨N, hN⟩ := Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_pow_mul_isIntegral (C.firstChart i) _ hg hE hf
  exact ⟨N, mem_normalizedBlowup_of_isIntegral (A := A) _ _ _ hN⟩

variable {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {κ : Type u} [Field κ]

private lemma exists_rees_representation {𝔞 𝔠 IS : Ideal A} {Q : BigradedData A K} (hR : IsReesData Q 𝔠 IS) (C : ChartChain A K)
    (hC : IsRegularChartChain 𝔞 𝔠 IS C) (φ : K →+* KB) (Dv : Subalgebra B KB) (η : Dv →+* HahnRing κ) (i : Fin C.numFirstCharts)
    (l : Fin (C.numSecondCharts i)) (hD : ∀ f ∈ C.secondChart i l, φ f ∈ Dv) (hmem : ∀ ν x, x ∈ Q.piece ν → φ x ∈ Dv)
    (hc : ∀ z : Dv, (z : KB) = φ (algebraMap A K (C.firstGenerator i)) → η z ≠ 0) :
    ∀ f : C.secondChart i l, ∃ (ν : ℕ × ℕ) (xa xb : K) (_ : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      (f : K) * xb = xa ∧ η ⟨φ xb, hmem ν xb hb⟩ ≠ 0 := by
  obtain ⟨h1, h2, h3, -, -, ⟨e, he⟩, -⟩ := hC
  have hgX : C.secondGenerator i l ∈ C.firstChart i := (h3 i l).1
  have hgu : IsUnit (C.secondGenerator i l) := isUnit_of_mem_nonZeroDivisors_localization A (h3 i l).2
  have hXX' : ∀ y ∈ C.firstChart i, y ∈ C.secondChart i l := fun y hy =>
    adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inl hy))
  have hcX : algebraMap A K (C.firstGenerator i) ∈ C.firstChart i := (C.firstChart i).algebraMap_mem _
  have hc0 : η ⟨φ (algebraMap A K (C.firstGenerator i)), hD _ (hXX' _ hcX)⟩ ≠ 0 := hc _ rfl
  have hg0 : η ⟨φ (C.secondGenerator i l), hD _ (hXX' _ hgX)⟩ ≠ 0 := by
    have hcb : C.firstGenerator i ∈ 𝔠 * (𝔠 * IS) := by rw [← h1]; exact Ideal.subset_span ⟨i, rfl⟩
    have hcIS : C.firstGenerator i ∈ IS :=
      (Ideal.mul_le_right : 𝔠 * IS ≤ IS) ((Ideal.mul_le_right : 𝔠 * (𝔠 * IS) ≤ 𝔠 * IS) hcb)
    have hs := he i _ (Ideal.pow_mem_pow hcIS e)
    rw [map_pow] at hs
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (C.firstChart i)).1 hs
    obtain ⟨w, hwdef⟩ : ∃ w : K, w = ∑ m, (r m : K) * (C.secondGenerator i m * Ring.inverse (C.secondGenerator i l)) := ⟨_, rfl⟩
    have hw : w ∈ C.secondChart i l := hwdef ▸
      Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (hXX' _ (r m).2)
        (adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨m, rfl⟩, rfl⟩)))
    have hcw : algebraMap A K (C.firstGenerator i) ^ e = C.secondGenerator i l * w := by
      rw [← hr, hwdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, show C.secondGenerator i l * ((r m : K) * (C.secondGenerator i m * Ring.inverse (C.secondGenerator i l))) =
        (r m : K) * C.secondGenerator i m * (C.secondGenerator i l * Ring.inverse (C.secondGenerator i l)) by ring, Ring.mul_inverse_cancel _ hgu,
        mul_one]
    have hDv : (⟨φ (algebraMap A K (C.firstGenerator i)), hD _ (hXX' _ hcX)⟩ : Dv) ^ e =
        ⟨φ (C.secondGenerator i l), hD _ (hXX' _ hgX)⟩ * ⟨φ w, hD _ hw⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      rw [← map_pow, hcw, map_mul]
    intro h0
    apply hc0
    have := congrArg η hDv
    rw [map_pow, map_mul, h0, zero_mul] at this
    exact pow_eq_zero_iff'.1 this |>.1
  intro f
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_chain C i l hgX (fun m => (h3 i m).1) hgu f.2
  obtain ⟨k, x, hx, hxy⟩ := exists_reesDegree_of_mem_chain hR C h1 i (h2 i) hN
  obtain ⟨kg, xg, hxg, hxgy⟩ := exists_reesDegree_of_mem_chain hR C h1 i (h2 i) hgX
  have hcM : algebraMap A K (C.firstGenerator i) ∈ Q.piece (1, 1) := by
    rw [mem_diagonal_iff_integralOver_pow hR]
    exact integralOverIdeal_of_mem (by rw [pow_one, ← h1]; exact Ideal.subset_span ⟨i, rfl⟩)
  have hbM : algebraMap A K (C.firstGenerator i) ^ k * xg ^ N ∈ Q.piece (k + N * kg, k + N * kg) := by
    have := Q.mul_mem_piece _ _ _ _ (pow_mem_reesDegree_nsmul Q hcM k) (pow_mem_reesDegree_nsmul Q hxg N)
    convert this using 2
    ext <;> simp
  have haM : x * algebraMap A K (C.firstGenerator i) ^ (N * kg) ∈ Q.piece (k + N * kg, k + N * kg) := by
    have := Q.mul_mem_piece _ _ _ _ hx (pow_mem_reesDegree_nsmul Q hcM (N * kg))
    convert this using 2
    ext <;> simp
  refine ⟨_, _, _, haM, hbM, ?_, ?_⟩
  · rw [← hxy, ← hxgy]; ring
  · have hDv : (⟨φ (algebraMap A K (C.firstGenerator i) ^ k * xg ^ N), hmem _ _ hbM⟩ : Dv) =
        (⟨φ (algebraMap A K (C.firstGenerator i)), hD _ (hXX' _ hcX)⟩ : Dv) ^ k *
          ((⟨φ (C.secondGenerator i l), hD _ (hXX' _ hgX)⟩ : Dv) * ⟨φ (algebraMap A K (C.firstGenerator i)), hD _ (hXX' _ hcX)⟩ ^ kg) ^ N := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      rw [← hxgy]
      simp only [map_mul, map_pow]
    rw [hDv, map_mul, map_pow, map_pow, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ (mul_ne_zero hg0 (pow_ne_zero _ hc0)))

private lemma eval_ne_zero_of_second_chart (C : ChartChain A K) {F : Type*} [FunLike F A B] [RingHomClass F A B] (a₁ a₂ : F) (φ₂ : K →+* KB)
    (hφ₂ : ∀ a, φ₂ (algebraMap A K a) = algebraMap B KB (a₂ a))
    (h𝔟 : (Ideal.span (Set.range C.firstGenerator)).map a₁ = (Ideal.span (Set.range C.firstGenerator)).map a₂)
    (Dv : Subalgebra B KB) (η : Dv →+* HahnRing κ) (i i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i'))
    (hnz : C.firstGenerator i' ∈ nonZeroDivisors A) (hD : ∀ f ∈ C.secondChart i' l', φ₂ f ∈ Dv)
    (hc1 : η (algebraMap B Dv (a₁ (C.firstGenerator i))) ≠ 0) :
    ∀ z : Dv, (z : KB) = φ₂ (algebraMap A K (C.firstGenerator i')) → η z ≠ 0 := by
  have hXX' : ∀ y ∈ C.firstChart i', y ∈ C.secondChart i' l' := fun y hy =>
    adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inl hy))
  have hcu : IsUnit (algebraMap A K (C.firstGenerator i')) := _root_.Desingularization.FunctorialResolution.NormalizedChartIdeals.isUnit_algebraMap_of_mem_nonZeroDivisors hnz
  have hcX : algebraMap A K (C.firstGenerator i') ∈ C.firstChart i' := (C.firstChart i').algebraMap_mem _
  set z₀ : Dv := ⟨φ₂ (algebraMap A K (C.firstGenerator i')), hD _ (hXX' _ hcX)⟩ with hz₀
  have key : (Ideal.span (Set.range C.firstGenerator)).map a₂ ≤ (Ideal.span {z₀}).comap (algebraMap B Dv) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    show algebraMap B Dv (a₂ (C.firstGenerator m)) ∈ Ideal.span {z₀}
    rw [Ideal.mem_span_singleton']
    have hq : algebraMap A K (C.firstGenerator m) * Ring.inverse (algebraMap A K (C.firstGenerator i')) ∈ C.firstChart i' :=
      adjoin_ratios_le_normalizedBlowup (A := A) _ _ _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨m, rfl⟩, rfl⟩))
    refine ⟨⟨_, hD _ (hXX' _ hq)⟩, ?_⟩
    apply Subtype.ext
    simp only [hz₀, MulMemClass.coe_mul]
    rw [← map_mul, mul_assoc, Ring.inverse_mul_cancel _ hcu, mul_one, hφ₂]
    rfl
  have hm1 : a₁ (C.firstGenerator i) ∈ (Ideal.span (Set.range C.firstGenerator)).map a₂ := by
    rw [← h𝔟]; exact Ideal.mem_map_of_mem a₁ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (key hm1)
  intro z hz h0
  have hzz : z = z₀ := Subtype.ext hz
  apply hc1
  rw [← hw, map_mul, ← hzz, h0, mul_zero]

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  {κ : Type u} [Field κ]

lemma sSup_norm_image_generators_eq_one {F : Type*} [FunLike F A B] [RingHomClass F A B] (a : F) (φ : K →+* KB)
    (hφ : ∀ b : A, φ (algebraMap A K b) = algebraMap B KB (a b))
    (Dv : Subalgebra B KB) (η : Dv →+* HahnRing κ) (X' : Subalgebra A K) {mJ : ℕ} (JG : Fin mJ → K)
    (hJX : ∀ m, JG m ∈ X') (hD : ∀ f ∈ X', φ f ∈ Dv) (e : ℕ) (σ : A)
    (he : algebraMap A K (σ ^ e) ∈ Submodule.span X' (Set.range JG))
    (hσ : hahnNorm (η (algebraMap B Dv (a σ))) = 1) :
    sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : KB) ∈ φ '' Set.range JG}) = 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun X').1 he
  have hc' : ∑ m, (⟨φ (c m), hD _ (c m).2⟩ : Dv) * ⟨φ (JG m), hD _ (hJX m)⟩ = algebraMap B Dv (a σ) ^ e := by
    apply Subtype.ext
    have h2 := congrArg φ hc
    simp only [map_sum, Subalgebra.smul_def, smul_eq_mul, map_mul, hφ, map_pow] at h2
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [h2]; rfl
  have hsum := congrArg η hc'
  rw [map_sum, map_pow] at hsum
  simp only [map_mul] at hsum
  have hex : ∃ m, hahnNorm (η ⟨φ (JG m), hD _ (hJX m)⟩) = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ m, hahnNorm (η ⟨φ (JG m), hD _ (hJX m)⟩) < 1 := fun m => lt_of_le_of_ne (HahnNorm.hahnNorm_le_one _) (hne m)
    have h3 := norm_sum_lt Finset.univ
      (fun m => η ⟨φ (c m), hD _ (c m).2⟩ * η ⟨φ (JG m), hD _ (hJX m)⟩) one_pos
      (fun m _ => by
        rw [HahnNorm.hahnNorm_mul]
        exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans_lt (hlt m))
    rw [hsum, evaluationNorm_pow, hσ, one_pow] at h3
    exact lt_irrefl _ h3
  obtain ⟨m, hm⟩ := hex
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨φ (JG m), hD _ (hJX m)⟩, ⟨JG m, ⟨m, rfl⟩, rfl⟩, hm⟩, ?_⟩
  rintro r ⟨z, -, rfl⟩
  exact HahnNorm.hahnNorm_le_one _

lemma norm_image_eq_image (φ : K →+* KB) (Dv : Subalgebra B KB) (η : Dv →+* HahnRing κ) (X' : Subalgebra A K)
    (hD : ∀ f ∈ X', φ f ∈ Dv) (S : Set K) (hS : S ⊆ X') :
    (fun f : X' => hahnNorm (η ⟨φ f, hD f.1 f.2⟩)) '' {f | (f : K) ∈ S} =
      (fun z : Dv => hahnNorm (η z)) '' {z | (z : KB) ∈ φ '' S} := by
  ext r; constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨φ f, hD f.1 f.2⟩, ⟨f, hf, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨g, hg, hgz⟩, rfl⟩
    refine ⟨⟨g, hS hg⟩, hg, ?_⟩
    show hahnNorm (η ⟨φ g, hD g (hS hg)⟩) = hahnNorm (η z)
    rw [show (⟨φ g, hD g (hS hg)⟩ : Dv) = z from Subtype.ext hgz]

end

section

attribute [local instance] globalSectionsAlgebra

def NormEqAtPoint : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (j : ℕ) (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
    ∀ (ι : Type) (Ach : ι → Subalgebra k G.jetSetup.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k G.jetSetup.AmbientFunctionField) (d : ℕ)
      (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
      NormInvariantUnderGroupoid G.jetSetup Ach J → IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C →
      GeneratorNormsMatchSections G.jetSetup Ach J d (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
      ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
        (P : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) B (FractionRing B))
        (β : Fin P.relativeDimension → B), (MvPolynomial.eval₂Hom (P.a₁ : Γ(W.scheme, ⊤) →+* B) β).Etale →
        (MvPolynomial.eval₂Hom (P.a₂ : Γ(W.scheme, ⊤) →+* B) β).Etale →
        ∀ (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i'))
          (Dv : Subalgebra B (FractionRing B)), (∀ f ∈ C.secondChart i l, P.φ₁ f ∈ Dv) →
          (∀ f ∈ C.secondChart i' l', P.φ₂ f ∈ Dv) → (∀ z : FractionRing B, IsIntegral Dv z → z ∈ Dv) →
          ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : Dv →+* HahnRing κ),
            (∀ c : k, η (algebraMap B Dv (algebraMap k B c)) = algebraMap k (HahnRing κ) c) →
            (∀ z : Dv, (z : FractionRing B) = P.φ₁ (algebraMap _ _ (C.firstGenerator i)) → η z ≠ 0) →
            sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₁ '' Set.range (C.thirdGenerator i l)}) =
              sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₂ '' Set.range (C.thirdGenerator i' l')})

private theorem norm_eq_at_point_of_chain : NormEqAtPoint.{u} := by
  intro k _ _ _ p _ _ j R W w G ι Ach J d C hPsi hC hJN B _ _ _ _ P β hβ₁ hβ₂ i l i' l' Dv hD₁ hD₂ hDic κ _ _ hκ
    η hηk hT
  classical
  let _ : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
  have hQIS : G.reesData.baseIdeal = singularLocusIdeal R W := G.isRees.1
  have hM : ∀ ν x, x ∈ G.reesData.piece ν ↔
      IsIntegralOverIdeal ((G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) ^ (ν.1 + ν.2) * singularLocusIdeal R W ^ ν.2) x :=
    fun ν x => Set.ext_iff.1 (G.isRees.2 ν) x
  have := G.jetSetup.finiteType
  have : IsNoetherianRing Γ(W.scheme, ⊤) := Algebra.FiniteType.isNoetherianRing k _
  have hR := G.isRees
  obtain ⟨𝔠, h𝔠⟩ : ∃ 𝔠, G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent = 𝔠 := ⟨_, rfl⟩
  have h𝔠Y : 𝔠.map P.a₁ = 𝔠.map P.a₂ := by
    rw [← h𝔠]; simp only [Ideal.map_mul, Ideal.map_pow, P.map_first_ideal_eq, P.map_second_ideal_eq]
  rw [h𝔠] at hC hM hR
  let g : B →+* HahnRing κ := η.comp (algebraMap B Dv)
  have hφ₁' : ∀ a, P.φ₁ (algebraMap _ (FractionRing Γ(W.scheme, ⊤)) a) = algebraMap B (FractionRing B) (P.a₁ a) :=
    fun a => RingHom.congr_fun P.comp_algebraMap₁ a
  have hφ₂' : ∀ a, P.φ₂ (algebraMap _ (FractionRing Γ(W.scheme, ⊤)) a) = algebraMap B (FractionRing B) (P.a₂ a) :=
    fun a => RingHom.congr_fun P.comp_algebraMap₂ a
  have hηφ₁ : ∀ a (h : P.φ₁ (algebraMap _ (FractionRing Γ(W.scheme, ⊤)) a) ∈ Dv), η ⟨_, h⟩ = g (P.a₁ a) :=
    fun a _ => congrArg η (Subtype.ext (hφ₁' a))
  have hηφ₂ : ∀ a (h : P.φ₂ (algebraMap _ (FractionRing Γ(W.scheme, ⊤)) a) ∈ Dv), η ⟨_, h⟩ = g (P.a₂ a) :=
    fun a _ => congrArg η (Subtype.ext (hφ₂' a))
  have hISY : (singularLocusIdeal R W).map P.a₁ = (singularLocusIdeal R W).map P.a₂ := P.map_second_ideal_eq
  obtain ⟨γ, hγ, hγm⟩ := exists_generator_of_max_norm g P.a₁ 𝔠 (IsNoetherian.noetherian 𝔠)
  obtain ⟨σ, hσ, hσm⟩ := exists_generator_of_max_norm g P.a₁ (singularLocusIdeal R W) (IsNoetherian.noetherian (singularLocusIdeal R W))
  obtain ⟨γ₂, hγ₂, hγ₂m⟩ := exists_generator_of_max_norm g P.a₂ 𝔠 (IsNoetherian.noetherian 𝔠)
  obtain ⟨σ₂, hσ₂, hσ₂m⟩ := exists_generator_of_max_norm g P.a₂ (singularLocusIdeal R W) (IsNoetherian.noetherian (singularLocusIdeal R W))
  obtain ⟨hC1, hC2, -, hC4, -, -, ⟨e, hCe⟩, -⟩ := id hC
  have hJX : ∀ i l l', C.thirdGenerator i l l' ∈ C.secondChart i l := fun i l l' => (hC4 i l l').1
  have hcc : C.firstGenerator i ∈ 𝔠 * (𝔠 * (singularLocusIdeal R W)) := by rw [← hC1]; exact Ideal.subset_span ⟨i, rfl⟩
  have hcc𝔠 : C.firstGenerator i ∈ 𝔠 := (Ideal.mul_le_left : 𝔠 * (𝔠 * (singularLocusIdeal R W)) ≤ 𝔠) hcc
  have hccIS : C.firstGenerator i ∈ (singularLocusIdeal R W) :=
    (Ideal.mul_le_right : 𝔠 * (singularLocusIdeal R W) ≤ (singularLocusIdeal R W)) ((Ideal.mul_le_right : 𝔠 * (𝔠 * (singularLocusIdeal R W)) ≤ 𝔠 * (singularLocusIdeal R W)) hcc)
  have hgcc : g (P.a₁ (C.firstGenerator i)) ≠ 0 := hT _ (hφ₁' _).symm
  have hpos : 0 < hahnNorm (g (P.a₁ (C.firstGenerator i))) :=
    lt_of_le_of_ne (HahnNorm.hahnNorm_nonneg _) (fun h => hgcc (HahnNorm.hahnNorm_eq_zero_iff.1 h.symm))
  have hc0 : 0 < hahnNorm (g (P.a₁ γ)) := hpos.trans_le (hγm _ (Ideal.mem_map_of_mem _ hcc𝔠))
  have ht0 : 0 < hahnNorm (g (P.a₁ σ)) := hpos.trans_le (hσm _ (Ideal.mem_map_of_mem _ hccIS))
  have hcne : g (P.a₁ γ) ≠ 0 := fun h => by rw [h, HahnNorm.hahnNorm_zero] at hc0; exact lt_irrefl _ hc0
  have htne : g (P.a₁ σ) ≠ 0 := fun h => by rw [h, HahnNorm.hahnNorm_zero] at ht0; exact lt_irrefl _ ht0
  rcases (HahnNorm.hahnNorm_le_one (g (P.a₁ σ))).lt_or_eq with ht1 | ht1
  swap
  · have hσ₂1 : hahnNorm (g (P.a₂ σ₂)) = 1 := by
      refine le_antisymm (HahnNorm.hahnNorm_le_one _) ?_
      rw [← ht1]
      exact hσ₂m _ (by rw [← hISY]; exact Ideal.mem_map_of_mem _ hσ)
    rw [sSup_norm_image_generators_eq_one P.a₁ P.φ₁ hφ₁' Dv η (C.secondChart i l) (C.thirdGenerator i l) (hJX i l) hD₁ e σ
        (hCe i l _ (Ideal.pow_mem_pow hσ e)) ht1,
      sSup_norm_image_generators_eq_one P.a₂ P.φ₂ hφ₂' Dv η (C.secondChart i' l') (C.thirdGenerator i' l') (hJX i' l') hD₂ e σ₂
        (hCe i' l' _ (Ideal.pow_mem_pow hσ₂ e)) hσ₂1]
  · let c := g (P.a₁ γ)
    let t := g (P.a₁ σ)
    let N : ℕ × ℕ → HahnRing κ := fun ν => c ^ (ν.1 + ν.2) * t ^ ν.2
    have hN : ∀ ν, N ν ≠ 0 := fun ν => mul_ne_zero (pow_ne_zero _ hcne) (pow_ne_zero _ htne)
    have h0 : N 0 = 1 := by simp [N]
    have hadd : ∀ ν ν', N (ν + ν') = N ν * N ν' := by
      intro ν ν'; simp only [N, Prod.fst_add, Prod.snd_add]; ring
    have hNt : ∀ n n', N (n, n' + 1) = t * N (n + 1, n') := by intro n n'; simp only [N]; ring
    have hnN : ∀ ν, hahnNorm (N ν) = hahnNorm c ^ (ν.1 + ν.2) * hahnNorm t ^ ν.2 := by
      intro ν; simp only [N, HahnNorm.hahnNorm_mul, evaluationNorm_pow]
    have hBν : ∀ ν, ∀ b ∈ (𝔠.map P.a₁) ^ (ν.1 + ν.2) * ((singularLocusIdeal R W).map P.a₁) ^ ν.2, hahnNorm (g b) ≤ hahnNorm (N ν) := by
      intro ν b hb; rw [hnN]; exact norm_bound_mul g (norm_bound_pow g hγm _) (norm_bound_pow g hσm _) b hb
    have hBA₁ : ∀ ν, ∀ b ∈ (𝔠 ^ (ν.1 + ν.2) * (singularLocusIdeal R W) ^ ν.2).map P.a₁, hahnNorm (g b) ≤ hahnNorm (N ν) := by
      intro ν b hb; rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hb; exact hBν ν b hb
    have hBA₂ : ∀ ν, ∀ b ∈ (𝔠 ^ (ν.1 + ν.2) * (singularLocusIdeal R W) ^ ν.2).map P.a₂, hahnNorm (g b) ≤ hahnNorm (N ν) := by
      intro ν b hb; rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, ← h𝔠Y, ← hISY] at hb; exact hBν ν b hb
    have hmd₁ : ∀ ν x, x ∈ G.reesData.piece ν → ∃ h : P.φ₁ x ∈ Dv, N ν ∣ η ⟨_, h⟩ := fun ν x hx =>
      exists_mem_dvd_of_integralOverIdeal Dv hDic η (hN ν) (hBA₁ ν) _ (integralOverIdeal_map P.a₁ P.φ₁ hφ₁' _ x ((hM ν x).1 hx))
    have hmd₂ : ∀ ν x, x ∈ G.reesData.piece ν → ∃ h : P.φ₂ x ∈ Dv, N ν ∣ η ⟨_, h⟩ := fun ν x hx =>
      exists_mem_dvd_of_integralOverIdeal Dv hDic η (hN ν) (hBA₂ ν) _ (integralOverIdeal_map P.a₂ P.φ₂ hφ₂' _ x ((hM ν x).1 hx))
    have hmem₁ : ∀ ν x, x ∈ G.reesData.piece ν → P.φ₁ x ∈ Dv := fun ν x hx => (hmd₁ ν x hx).1
    have hmem₂ : ∀ ν x, x ∈ G.reesData.piece ν → P.φ₂ x ∈ Dv := fun ν x hx => (hmd₂ ν x hx).1
    have hdiv₁ : ∀ ν x (hx : x ∈ G.reesData.piece ν), N ν ∣ η ⟨P.φ₁ x, hmem₁ ν x hx⟩ := fun ν x hx => (hmd₁ ν x hx).2
    have hdiv₂ : ∀ ν x (hx : x ∈ G.reesData.piece ν), N ν ∣ η ⟨P.φ₂ x, hmem₂ ν x hx⟩ := fun ν x hx => (hmd₂ ν x hx).2
    have hM10 : ∀ a ∈ 𝔠, algebraMap _ (FractionRing Γ(W.scheme, ⊤)) a ∈ G.reesData.piece (0 + 1, 0) := fun a ha =>
      (hM _ _).2 (integralOverIdeal_of_mem (by simpa using ha))
    have hM01 : ∀ a ∈ 𝔠, ∀ b ∈ (singularLocusIdeal R W), algebraMap _ (FractionRing Γ(W.scheme, ⊤)) (a * b) ∈ G.reesData.piece (0, 0 + 1) :=
      fun a ha b hb => (hM _ _).2 (integralOverIdeal_of_mem (by simpa using Ideal.mul_mem_mul ha hb))
    have hgood₁ : ∃ (n n' : ℕ) (m₁ m₂ : FractionRing Γ(W.scheme, ⊤)) (h₁ : m₁ ∈ G.reesData.piece (n + 1, 0))
        (h₂ : m₂ ∈ G.reesData.piece (0, n' + 1)) (u₁ u₂ : (HahnRing κ)ˣ),
        η ⟨P.φ₁ m₁, hmem₁ _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧ η ⟨P.φ₁ m₂, hmem₁ _ _ h₂⟩ = u₂ * N (0, n' + 1) := by
      refine ⟨0, 0, _, _, hM10 γ hγ, hM01 γ hγ σ hσ, 1, 1, ?_, ?_⟩
      · rw [hηφ₁, Units.val_one, one_mul]; simp only [N]; ring
      · rw [hηφ₁, Units.val_one, one_mul, map_mul, map_mul]; simp only [N]; ring
    have hγ₂eq : hahnNorm (g (P.a₂ γ₂)) = hahnNorm c :=
      le_antisymm (hγm _ (by rw [h𝔠Y]; exact Ideal.mem_map_of_mem _ hγ₂))
        (hγ₂m _ (by rw [← h𝔠Y]; exact Ideal.mem_map_of_mem _ hγ))
    have hσ₂eq : hahnNorm (g (P.a₂ σ₂)) = hahnNorm t :=
      le_antisymm (hσm _ (by rw [hISY]; exact Ideal.mem_map_of_mem _ hσ₂))
        (hσ₂m _ (by rw [← hISY]; exact Ideal.mem_map_of_mem _ hσ))
    obtain ⟨u₁, hu₁⟩ := exists_unit_mul_of_norm_eq hcne hγ₂eq
    obtain ⟨u₂, hu₂⟩ := exists_unit_mul_of_norm_eq htne hσ₂eq
    have hgood₂ : ∃ (n n' : ℕ) (m₁ m₂ : FractionRing Γ(W.scheme, ⊤)) (h₁ : m₁ ∈ G.reesData.piece (n + 1, 0))
        (h₂ : m₂ ∈ G.reesData.piece (0, n' + 1)) (u₁ u₂ : (HahnRing κ)ˣ),
        η ⟨P.φ₂ m₁, hmem₂ _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧ η ⟨P.φ₂ m₂, hmem₂ _ _ h₂⟩ = u₂ * N (0, n' + 1) := by
      refine ⟨0, 0, _, _, hM10 γ₂ hγ₂, hM01 γ₂ hγ₂ σ₂ hσ₂, u₁, u₁ * u₂, ?_, ?_⟩
      · rw [hηφ₂, hu₁]; simp only [N]; ring
      · rw [hηφ₂, map_mul, map_mul, hu₁, hu₂, Units.val_mul]; simp only [N]; ring
    obtain ⟨P₁, hP₁⟩ := exists_formalPoint_of_weights G.reesData Dv.toSubring P.φ₁ η N hN h0 hadd hmem₁ hdiv₁ hgood₁
    obtain ⟨P₂, hP₂⟩ := exists_formalPoint_of_weights G.reesData Dv.toSubring P.φ₂ η N hN h0 hadd hmem₂ hdiv₂ hgood₂
    have hk₁ : ∀ c' : k, η ⟨P.φ₁ (algebraMap _ _ (algebraMap k _ c')), hmem₁ 0 _ (algebraMap_mem_degree_zero G.reesData _)⟩ =
        algebraMap k (HahnRing κ) c' := by
      intro c'; rw [hηφ₁, AlgHom.commutes]; exact hηk c'
    have hk₂ : ∀ c' : k, η ⟨P.φ₂ (algebraMap _ _ (algebraMap k _ c')), hmem₂ 0 _ (algebraMap_mem_degree_zero G.reesData _)⟩ =
        algebraMap k (HahnRing κ) c' := by
      intro c'; rw [hηφ₂, AlgHom.commutes]; exact hηk c'
    have hG₁ := goodPoint_of_weights G.reesData Dv.toSubring P.φ₁ η N G.jetSetup hN h0 hmem₁ P₁ hP₁ t hNt hk₁ ht0 ht1
    have hG₂ := goodPoint_of_weights G.reesData Dv.toSubring P.φ₂ η N G.jetSetup hN h0 hmem₂ P₂ hP₂ t hNt hk₂ ht0 ht1
    have h𝔟Y : (Ideal.span (Set.range C.firstGenerator)).map P.a₁ = (Ideal.span (Set.range C.firstGenerator)).map P.a₂ := by
      rw [hC1]; simp only [Ideal.map_mul, h𝔠Y, hISY]
    have hc2 := eval_ne_zero_of_second_chart C P.a₁ P.a₂ P.φ₂ hφ₂' h𝔟Y Dv η i i' l' (hC2 i') hD₂ hgcc
    have hO₁ := formalPointOver_of_weights G.reesData Dv.toSubring P.φ₁ η N hN hmem₁ P₁ hP₁ (C.secondChart i l) hD₁
      (exists_rees_representation hR C hC P.φ₁ Dv η i l hD₁ hmem₁ hT)
    have hO₂ := formalPointOver_of_weights G.reesData Dv.toSubring P.φ₂ η N hN hmem₂ P₂ hP₂ (C.secondChart i' l') hD₂
      (exists_rees_representation hR C hC P.φ₂ Dv η i' l' hD₂ hmem₂ hc2)
    obtain ⟨i₀, y₁, hy₁, hS₁⟩ := hJN ⟨i, l⟩ κ hκ P₁ t _ hG₁ hO₁
    obtain ⟨i₁, y₂, hy₂, hS₂⟩ := hJN ⟨i', l'⟩ κ hκ P₂ t _ hG₂ hO₂
    obtain ⟨QB, hQB⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalBirees_exists B (FractionRing B) (𝔠.map P.a₁) ((singularLocusIdeal R W).map P.a₁)
    have hQ : IsReesData G.reesData 𝔠 G.reesData.baseIdeal := by rw [hQIS]; exact hR
    have hDQB : ∀ ν z, z ∈ QB.piece ν → ∃ hz : z ∈ Dv, N ν ∣ η ⟨z, hz⟩ := fun ν z hz =>
      exists_mem_dvd_of_integralOverIdeal Dv hDic η (hN ν) (hBν ν) z ((Set.ext_iff.1 (hQB.2 ν) z).1 hz)
    have hIY : ∀ x ∈ G.reesData.baseIdeal.map P.a₁, t ∣ η (algebraMap B Dv x) := by
      rw [hQIS]; intro x hx; exact (HahnNorm.dvd_iff_hahnNorm_le htne).2 (hσm x hx)
    obtain ⟨ε, e1, e2, e3, e4, e5⟩ := exists_epsilon_of_smooth_pair G.jetSetup (le_of_eq G.jetIdeal_eq) 𝔠 hQ P.a₁ P.a₂ P.smooth₁ P.smooth₂
      (by rw [hQIS]; exact hISY) h𝔠Y P.φ₁ P.φ₂ P.comp_algebraMap₁ P.comp_algebraMap₂ P.relativeDimension β hβ₁ hβ₂ Dv η t ht0 ht1 hIY N hN h0 hmem₁ hmem₂
      QB (by rw [hQIS]; exact hQB) hDQB P₁ P₂ hP₁ hP₂ hG₁ hG₂
    have hEq := hPsi κ hκ P₁ P₂ t ε hG₁ hG₂ e1 e2 e3 e4 e5 i₀ y₁ i₁ y₂ hy₁ hy₂
    have hS₁' : sSup ((fun f : C.secondChart i l => hahnNorm (η ⟨P.φ₁ f, hD₁ f.1 f.2⟩)) ''
        {f | (f : FractionRing Γ(W.scheme, ⊤)) ∈ Set.range (C.thirdGenerator i l)}) =
        setNorm y₁ {a : Ach i₀ | (a : G.jetSetup.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d := hS₁
    have hS₂' : sSup ((fun f : C.secondChart i' l' => hahnNorm (η ⟨P.φ₂ f, hD₂ f.1 f.2⟩)) ''
        {f | (f : FractionRing Γ(W.scheme, ⊤)) ∈ Set.range (C.thirdGenerator i' l')}) =
        setNorm y₂ {a : Ach i₁ | (a : G.jetSetup.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₁)} ^ d := hS₂
    have e₁ := norm_image_eq_image P.φ₁ Dv η (C.secondChart i l) hD₁ (Set.range (C.thirdGenerator i l)) (by rintro _ ⟨m, rfl⟩; exact hJX i l m)
    have e₂ := norm_image_eq_image P.φ₂ Dv η (C.secondChart i' l') hD₂ (Set.range (C.thirdGenerator i' l')) (by rintro _ ⟨m, rfl⟩; exact hJX i' l' m)
    exact (congrArg sSup e₁).symm.trans
      (hS₁'.trans ((congrArg (· ^ d) hEq).trans (hS₂'.symm.trans (congrArg sSup e₂))))

theorem norm_eq_at_point : NormEqAtPoint.{u} := norm_eq_at_point_of_chain

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
