import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Descent.LiftClassDD
import LargeCharacteristic.Excellent.DimensionInequality
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Mixed.LogGerm.CatenaryHeight

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Valuations

section LogBasicNHelpers

open LaurentPolynomial

private theorem logBasicN_level_mono {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    {ω ω' : Fin n → ℝ} (h : ∀ i, ω i ≤ ω' i) (a : ℝ) :
    valuativeLevel z ω a ≤ valuativeLevel z ω' a := by
  intro g hg v hv h0 r hr hz
  exact hg v hv h0 r hr fun i =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h i) hr)) (hz i)

private theorem logBasicN_dominating (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ∃ v : RealValuation A, v.supp = ⊥ ∧ (∀ y, 0 ≤ v y) ∧ ∀ y ∈ maximalIdeal A, 0 < v y := by
  classical
  let K := FractionRing A
  let f : A →+* K := algebraMap A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  have hsupp : ∀ v : RealValuation K, (v.comap f).supp = ⊥ := by
    intro v
    ext y
    rw [AddValuation.mem_supp_iff, Ideal.mem_bot]
    show v (f y) = ⊤ ↔ y = 0
    rw [AddValuation.top_iff, map_eq_zero_iff f hf]
  by_cases hm : maximalIdeal A = ⊥
  · refine ⟨(trivialRealValuation K).comap f, hsupp _, fun y => ?_, fun y hy => ?_⟩
    · show 0 ≤ trivialRealValuation K (f y)
      by_cases hy : f y = 0
      · rw [hy, AddValuation.map_zero]
        exact le_top
      · rw [trivialRealValuation_apply_of_ne_zero hy]
    · rw [hm, Ideal.mem_bot] at hy
      subst hy
      show 0 < trivialRealValuation K (f 0)
      rw [map_zero, AddValuation.map_zero]
      exact WithTop.coe_lt_top 0
  obtain ⟨V, hAV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (maximalIdeal A)
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hm
    rw [← hS]
    simp
  obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image S (fun b => V.valuation (f b)) hSne
  have hSm : ∀ b ∈ S, b ∈ maximalIdeal A := fun b hb => hS ▸ Submodule.subset_span hb
  have ha0 : f a ≠ 0 := by
    intro h0
    apply hm
    rw [← hS, Submodule.span_eq_bot]
    intro b hb
    have h1 := hamax b hb
    simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h1
    exact hf (by rw [h1, map_zero])
  have hdivV : ∀ b ∈ S, f b / f a ∈ V := by
    intro b hb
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hpos : 0 < V.valuation (f a) := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]
      exact ha0
    exact div_le_one_of_le₀ (hamax b hb) (le_of_lt hpos)
  let R : Subalgebra A K := Algebra.adjoin A ((fun b => f b / f a) '' (S : Set A))
  have hRV : ∀ x ∈ R, x ∈ V := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact hdivV b hb
    | algebraMap c => exact hAV c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hRN : IsNoetherianRing R := isNoetherianRing_of_fg
    ⟨S.image (fun b => f b / f a), by rw [Finset.coe_image]⟩
  have hmR : ∀ y ∈ maximalIdeal A, f y / f a ∈ R := by
    intro y hy
    rw [← hS] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero, zero_div]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_div]; exact R.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, mul_div_assoc]
      exact R.mul_mem (R.algebraMap_mem c) hx
  let R' : Subring K := R.toSubring
  have : IsNoetherianRing R' := hRN
  have hfR : ∀ y, f y ∈ R' := fun y => R.algebraMap_mem y
  let t : R' := ⟨f a, hfR a⟩
  have ht : ¬ IsUnit t := by
    rintro ⟨u, hu⟩
    have h1 : ((u⁻¹ : R'ˣ) : R') * t = 1 := by rw [← hu]; exact u.inv_mul
    have h2 : (((u⁻¹ : R'ˣ) : R') : K) * f a = 1 := congrArg Subtype.val h1
    have hinv : (f a)⁻¹ ∈ V := by
      rw [← eq_inv_of_mul_eq_one_left h2]
      exact hRV _ ((u⁻¹ : R'ˣ) : R').2
    have hunit : IsUnit (f.codRestrict V.toSubring hAV a) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(f a)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    exact (IsLocalRing.mem_maximalIdeal a).1 (hSm a haS) (isUnit_of_map_unit _ _ hunit)
  have hspan : Ideal.span {t} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hspan
  have hPp : P.IsPrime := hP.1.1
  have htP : t ∈ P := hP.1.2 (Ideal.mem_span_singleton_self t)
  let B : Subring K := (LocalSubring.ofPrime R' P).toSubring
  have : IsLocalization.AtPrime B P := inferInstance
  have hBn : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  have hRB : ∀ x ∈ R', x ∈ B := fun x hx => LocalSubring.le_ofPrime R' P hx
  have : IsFractionRing B K := by
    refine IsFractionRing.of_field B K fun z => ?_
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨⟨_, hRB _ (hfR p)⟩, ⟨_, hRB _ (hfR q)⟩, rfl⟩
  have hdim : ringKrullDim B = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P B]
    have hle : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have hne : P.height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      rw [h] at htP
      have : t = 0 := by simpa using htP
      exact ha0 (congrArg Subtype.val this)
    have : P.height = 1 := le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
    rw [this]
    rfl
  have hnu : (⟨f a, hRB _ (hfR a)⟩ : B) ∈ nonunits B := by
    intro hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B P t).1 hu htP
  have hne : (⟨f a, hRB _ (hfR a)⟩ : B) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨v, hv0, hva⟩ := realValuationTest_of_localSubring B hdim hnu hne
  refine ⟨v.comap f, hsupp v, fun y => hv0 ⟨_, hRB _ (hfR y)⟩, fun y hy => ?_⟩
  show 0 < v (f y)
  have e : f y = f a * (f y / f a) := by rw [mul_div_cancel₀ _ ha0]
  rw [e, v.map_mul]
  have h1 : 0 ≤ v (f y / f a) := hv0 ⟨_, hRB _ (hmR y hy)⟩
  calc (0 : WithTop ℝ) < v (f a) := hva
    _ = v (f a) + 0 := (add_zero _).symm
    _ ≤ v (f a) + v (f y / f a) := add_le_add le_rfl h1

section CoreN

variable {A : Type*} [CommRing A] {k : ℕ}

private theorem logBasicN_II_one (z : Fin k → A) (nn : Fin k → ℕ) :
    (1 : A) ∈ valuativeMonomialIdeal z nn 0 :=
  Ideal.subset_span ⟨0, by simp, by simp⟩

private theorem logBasicN_II_mul (z : Fin k → A) (nn : Fin k → ℕ) {a b c : ℕ} (hc : c ≤ a + b)
    {x y : A} (hx : x ∈ valuativeMonomialIdeal z nn a) (hy : y ∈ valuativeMonomialIdeal z nn b) :
    x * y ∈ valuativeMonomialIdeal z nn c := by
  unfold valuativeMonomialIdeal at hx hy ⊢
  have hxy := Ideal.mul_mem_mul hx hy
  rw [Ideal.span_mul_span'] at hxy
  refine Ideal.span_mono ?_ hxy
  rintro _ ⟨u, ⟨β, hβ, rfl⟩, w, ⟨γ, hγ, rfl⟩, rfl⟩
  refine ⟨β + γ, ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    omega
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem logBasicN_rees_coeff (z : Fin k → A) (nn : Fin k → ℕ) {f : A[T;T⁻¹]}
    (hf : f ∈ valuativeReesAlgebra z nn) (e : ℤ) :
    f.coeff e ∈ valuativeMonomialIdeal z nn (-e).toNat := by
  induction hf using Algebra.adjoin_induction generalizing e with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact logBasicN_II_one z nn
      · exact zero_mem _
    · show (C (z i) * T (-(nn i : ℤ))).coeff e ∈ _
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [neg_neg, Int.toNat_natCast]
        apply Ideal.subset_span
        refine ⟨Pi.single i 1, ?_, ?_⟩
        · simp [Pi.single_apply]
        · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          simp
      · exact zero_mem _
  | algebraMap c =>
    rw [← C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      simpa using Ideal.mul_mem_left _ c (logBasicN_II_one z nn)
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx e) (hy e)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact Ideal.sum_mem _ fun h _ => logBasicN_II_mul z nn (by omega) (hx h) (hy (-h + e))

private theorem logBasicN_coeff_mem_of_map [IsLocalRing A] (z : Fin k → A) (nn : Fin k → ℕ)
    {c : valuativeReesAlgebra z nn}
    (hc : c ∈ (maximalIdeal A).map (algebraMap A (valuativeReesAlgebra z nn))) (e : ℤ) :
    (c : A[T;T⁻¹]).coeff e ∈ maximalIdeal A := by
  induction hc using Submodule.span_induction generalizing e with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    show (algebraMap A A[T;T⁻¹] y).coeff e ∈ _
    rw [← C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact hy
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx e) (hy e)
  | smul b x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact Ideal.sum_mem _ fun h _ => Ideal.mul_mem_left _ _ (hx (-h + e))

private theorem logBasicN_field_id {K : Type*} [CommRing K] {x y τ c : K} (kk d : ℕ) (a : ℕ → K)
    (hτ : τ * x = y ^ kk) (h1 : 1 = c + τ * ∑ i ∈ Finset.range (d + 1), a i * τ ^ i) :
    x ^ (d + 1) = c * x ^ (d + 1) +
      ∑ i ∈ Finset.range (d + 1), a i * (y ^ (kk * (i + 1)) * x ^ (d - i)) := by
  calc x ^ (d + 1) = (c + τ * ∑ i ∈ Finset.range (d + 1), a i * τ ^ i) * x ^ (d + 1) := by
        rw [← h1, one_mul]
    _ = _ := by
      rw [add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hp2 : x ^ (d + 1) = x ^ (i + 1) * x ^ (d - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp2, pow_mul, ← hτ]
      ring

private theorem logBasicN_adjoin_eq {B K : Type*} [CommRing B] [Field K] [Algebra B K]
    (hφ : Function.Injective (algebraMap B K)) (J : Ideal B) (hb t : B) (kk : ℕ) (τ : K)
    (hτ : τ * algebraMap B K hb = algebraMap B K t ^ kk)
    (h1 : (1 : Algebra.adjoin B {τ}) ∈ Ideal.span (algebraMap B (Algebra.adjoin B {τ}) '' (J : Set B) ∪
      {⟨τ, Algebra.self_mem_adjoin_singleton B τ⟩})) :
    ∃ c0 ∈ J, ∃ d : ℕ, ∃ P : ℕ → B, hb ^ (d + 1) = c0 * hb ^ (d + 1) +
      ∑ i ∈ Finset.range (d + 1), P i * (t ^ (kk * (i + 1)) * hb ^ (d - i)) := by
  set φ := algebraMap B K with hφdef
  set B' := Algebra.adjoin B {τ} with hB'def
  set τ' : B' := ⟨τ, Algebra.self_mem_adjoin_singleton B τ⟩ with hτ'def
  set κ := algebraMap B B' with hκdef
  have hκ : ∀ b : B, ((κ b : B') : K) = φ b := fun b => rfl
  have hB'dec : ∀ y ∈ B', ∃ b0 : B, ∃ w : B', y = φ b0 + τ * (w : K) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨0, 1, by rw [hx, map_zero, zero_add, OneMemClass.coe_one, mul_one]⟩
    | algebraMap b => exact ⟨b, 0, by rw [ZeroMemClass.coe_zero, mul_zero, add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨b1, w1, rfl⟩ := hx
      obtain ⟨b2, w2, rfl⟩ := hy
      exact ⟨b1 + b2, w1 + w2, by rw [map_add, AddMemClass.coe_add]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨b1, w1, rfl⟩ := hx
      obtain ⟨b2, w2, rfl⟩ := hy
      refine ⟨b1 * b2, w1 * κ b2 + κ b1 * w2 + τ' * w1 * w2, ?_⟩
      rw [map_mul, AddMemClass.coe_add, AddMemClass.coe_add, MulMemClass.coe_mul,
        MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, hκ, hκ]
      show _ = _ + τ * (_ + _ + τ * _ * _)
      ring
  have hdec : ∀ y ∈ Ideal.span (κ '' (J : Set B) ∪ {τ'}), ∃ c0 ∈ J, ∃ w : B',
      (y : K) = φ c0 + τ * w := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨μ, hμ, rfl⟩ | hx
      · exact ⟨μ, hμ, 0, by rw [ZeroMemClass.coe_zero, mul_zero, add_zero]; exact hκ μ⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨0, zero_mem _, 1, by rw [hx, map_zero, zero_add, OneMemClass.coe_one, mul_one]⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, hc1, w1, hw1⟩ := hx
      obtain ⟨c2, hc2, w2, hw2⟩ := hy
      exact ⟨c1 + c2, add_mem hc1 hc2, w1 + w2, by
        rw [AddMemClass.coe_add, hw1, hw2, map_add, AddMemClass.coe_add]; ring⟩
    | smul b x _ hx =>
      obtain ⟨c1, hc1, w1, hw1⟩ := hx
      obtain ⟨b0, w0, hb0⟩ := hB'dec b b.2
      refine ⟨b0 * c1, J.mul_mem_left _ hc1, w0 * κ c1 + κ b0 * w1 + τ' * w0 * w1, ?_⟩
      rw [smul_eq_mul, MulMemClass.coe_mul, hw1, hb0, map_mul, AddMemClass.coe_add,
        AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
        MulMemClass.coe_mul, hκ, hκ]
      show _ = _ + τ * (_ + _ + τ * _ * _)
      ring
  obtain ⟨c0, hc0, w, hw⟩ := hdec 1 h1
  have hw' : (w : K) ∈ (Polynomial.aeval τ : Polynomial B →ₐ[B] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact w.2
  obtain ⟨p, hp⟩ := hw'
  have hp' : Polynomial.aeval τ p = (w : K) := hp
  have hexp : (w : K) = ∑ i ∈ Finset.range (p.natDegree + 1), φ (p.coeff i) * τ ^ i := by
    rw [← hp', Polynomial.aeval_eq_sum_range]
    simp only [Algebra.smul_def]
    rfl
  have h1' : (1 : K) = φ c0 + τ * ∑ i ∈ Finset.range (p.natDegree + 1), φ (p.coeff i) * τ ^ i := by
    rw [← hexp, ← hw, OneMemClass.coe_one]
  refine ⟨c0, hc0, p.natDegree, p.coeff, hφ ?_⟩
  have key := logBasicN_field_id kk p.natDegree (fun i => φ (p.coeff i)) hτ h1'
  rw [map_add, map_mul, map_sum, map_pow]
  refine key.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]

private theorem logBasicN_assemble [IsLocalRing A] (z : Fin k → A) (nn : Fin k → ℕ) (kk : ℕ)
    (h : A) (d : ℕ) {c00 : A} (hc00 : c00 ∈ maximalIdeal A) (q : ℕ → A)
    (hq : ∀ i, q i ∈ valuativeMonomialIdeal z nn (kk * (i + 1)))
    (heq : h ^ (d + 1) = c00 * h ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), q i * h ^ (d - i)) :
    ∃ (m : ℕ) (c : ℕ → A), 1 ≤ m ∧ (∀ l, c l ∈ valuativeMonomialIdeal z nn (l * kk)) ∧
      h ^ m + ∑ l ∈ Finset.Icc 1 m, c l * h ^ (m - l) = 0 := by
  have hu : IsUnit (1 - c00) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits c00 hc00
  obtain ⟨ui, hui⟩ := isUnit_iff_exists_inv'.1 hu
  refine ⟨d + 1, fun l => if 1 ≤ l then -(ui * q (l - 1)) else 0, by omega, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs with hl
    · refine neg_mem (Ideal.mul_mem_left _ _ ?_)
      have := hq (l - 1)
      rwa [Nat.sub_add_cancel hl, mul_comm] at this
    · exact zero_mem _
  · have hre : ∑ l ∈ Finset.Icc 1 (d + 1), (if 1 ≤ l then -(ui * q (l - 1)) else 0) *
        h ^ (d + 1 - l) = ∑ i ∈ Finset.range (d + 1), -(ui * q i) * h ^ (d - i) := by
      refine Finset.sum_nbij' (fun l => l - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      · intro i hi
        simp only [Finset.mem_Icc, Finset.mem_range] at *
        omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        omega
      · intro i hi
        simp
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        rw [if_pos hl.1]
        congr 2
        omega
    rw [hre]
    have hS : ∑ i ∈ Finset.range (d + 1), q i * h ^ (d - i) = (1 - c00) * h ^ (d + 1) := by
      linear_combination (-1 : A) * heq
    have hS2 : ∑ i ∈ Finset.range (d + 1), -(ui * q i) * h ^ (d - i) =
        -(ui * ∑ i ∈ Finset.range (d + 1), q i * h ^ (d - i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hS2, hS]
    linear_combination (-(h ^ (d + 1))) * hui

private theorem logBasicN_coeff_eq (z : Fin k → A) (nn : Fin k → ℕ) (kk : ℕ) (h : A) (d : ℕ)
    (c0 : valuativeReesAlgebra z nn) (P : ℕ → valuativeReesAlgebra z nn)
    (hB : (algebraMap A (valuativeReesAlgebra z nn) h) ^ (d + 1) =
      c0 * (algebraMap A (valuativeReesAlgebra z nn) h) ^ (d + 1) +
      ∑ i ∈ Finset.range (d + 1), P i * ((⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
        valuativeReesAlgebra z nn) ^ (kk * (i + 1)) *
          (algebraMap A (valuativeReesAlgebra z nn) h) ^ (d - i))) :
    h ^ (d + 1) = (c0 : A[T;T⁻¹]).coeff 0 * h ^ (d + 1) +
      ∑ i ∈ Finset.range (d + 1), (P i : A[T;T⁻¹]).coeff (-((kk * (i + 1) : ℕ) : ℤ)) *
        h ^ (d - i) := by
  have hιc : ((algebraMap A (valuativeReesAlgebra z nn) h : valuativeReesAlgebra z nn) :
      A[T;T⁻¹]) = C h := by
    rw [C_eq_algebraMap]
    rfl
  have e5 : ∀ n : ℕ, ((C h) ^ n : A[T;T⁻¹]).coeff 0 = h ^ n := by
    intro n
    rw [← map_pow, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have e4 : ∀ (x : A[T;T⁻¹]) (n : ℕ), (x * (C h) ^ n).coeff 0 = x.coeff 0 * h ^ n := by
    intro x n
    rw [← map_pow, ← single_eq_C, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero]
  have e3 : ∀ (x : A[T;T⁻¹]) (m n : ℕ),
      (x * (T 1 ^ m * (C h) ^ n)).coeff 0 = x.coeff (-(m : ℤ)) * h ^ n := by
    intro x m n
    rw [← map_pow, T_pow, mul_one, mul_comm (T _), ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_mul_single_apply, zero_add]
  have hco := congrArg (fun f : valuativeReesAlgebra z nn => (f : A[T;T⁻¹]).coeff 0) hB
  simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, AddMemClass.coe_add,
    AddSubmonoidClass.coe_finsetSum, hιc] at hco
  rw [e5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, e4, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at hco
  refine hco.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => e3 _ _ _

private theorem logBasicN_val_case [IsDomain A] [IsLocalRing A] {S : Type*} [CommRing S]
    [IsDomain S] [IsNoetherianRing S] (j : A →+* S) (hj : Function.Injective j)
    (z : Fin k → A) (nn : Fin k → ℕ) (kk : ℕ) (h : A) (h0 : h ≠ 0) (τ' Tt : S) (g : Fin k → S)
    (hτ : j h * τ' = Tt ^ kk) (hT : Tt ≠ 0) (hg : ∀ i, j (z i) = g i * Tt ^ nn i)
    (I : Ideal S) (hI : I ≠ ⊤) (hjI : ∀ μ ∈ maximalIdeal A, j μ ∈ I) (hτI : τ' ∈ I)
    (hc : ∀ v : RealValuation A, v.supp = ⊥ → (∀ y, 0 ≤ v y) → (∀ y ∈ maximalIdeal A, 0 < v y) →
      ∀ r : ℝ, 0 ≤ r → (∀ i, (((nn i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        (((kk : ℝ) * r : ℝ) : WithTop ℝ) ≤ v h) : False := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let C' := Localization.AtPrime M
  have : IsNoetherianRing C' := IsLocalization.isNoetherianRing M.primeCompl C' inferInstance
  obtain ⟨u, hu0, hunn, hupos⟩ := logBasicN_dominating C'
  let ψ : S →+* C' := algebraMap S C'
  have hψ : Function.Injective ψ := IsLocalization.injective C' M.primeCompl_le_nonZeroDivisors
  have hmax : ∀ y ∈ I, ψ y ∈ maximalIdeal C' := fun y hy =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff C' M y).2 (hIM hy)
  have hfin : ∀ y : S, y ≠ 0 → u (ψ y) ≠ ⊤ := by
    intro y hy ht
    apply hy
    apply hψ
    rw [map_zero]
    have h2 : ψ y ∈ u.supp := (AddValuation.mem_supp_iff _ _).2 ht
    rw [hu0] at h2
    exact Ideal.mem_bot.1 h2
  let v : RealValuation A := u.comap (ψ.comp j)
  have hv : ∀ y, v y = u (ψ (j y)) := fun y => rfl
  have hvsupp : v.supp = ⊥ := by
    ext y
    rw [AddValuation.mem_supp_iff, Ideal.mem_bot, hv]
    constructor
    · intro hy
      by_contra hy0
      exact hfin (j y) ((map_ne_zero_iff j hj).2 hy0) hy
    · rintro rfl
      rw [map_zero, map_zero, AddValuation.map_zero]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hfin Tt hT)
  have hr0 : 0 ≤ r := by
    have h2 := hunn (ψ Tt)
    rw [← hr] at h2
    exact_mod_cast h2
  have hzv : ∀ i, (((nn i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i) := by
    intro i
    rw [hv, hg i, map_mul, map_pow, u.map_mul, u.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc (((nn i : ℝ) * r : ℝ) : WithTop ℝ) = 0 + (((nn i : ℝ) * r : ℝ) : WithTop ℝ) :=
          (zero_add _).symm
      _ ≤ _ := add_le_add (hunn _) le_rfl
  have hpos : ∀ y ∈ maximalIdeal A, 0 < v y := fun y hy => hupos _ (hmax _ (hjI y hy))
  have hkey := hc v hvsupp (fun y => hunn _) hpos r hr0 hzv
  have hτpos : 0 < u (ψ τ') := hupos _ (hmax _ hτI)
  have hrel : u (ψ (j h)) + u (ψ τ') = ((kk * r : ℝ) : WithTop ℝ) := by
    rw [← u.map_mul, ← map_mul, hτ, map_pow, u.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [hv] at hkey
  have hτ0 : τ' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hτ
    exact pow_ne_zero _ hT hτ.symm
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hfin (j h) ((map_ne_zero_iff j hj).2 h0))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hfin τ' hτ0)
  rw [← ht, ← hs] at hrel
  rw [← ht] at hkey
  rw [← hs] at hτpos
  have e1 : t + s = kk * r := by exact_mod_cast hrel
  have e2 : (kk : ℝ) * r ≤ t := by exact_mod_cast hkey
  have e3 : (0 : ℝ) < s := by exact_mod_cast hτpos
  linarith

private theorem logBasicN_core [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (z : Fin k → A)
    (nn : Fin k → ℕ) (kk : ℕ) (h : A)
    (hc : ∀ v : RealValuation A, v.supp = ⊥ → (∀ y, 0 ≤ v y) → (∀ y ∈ maximalIdeal A, 0 < v y) →
      ∀ r : ℝ, 0 ≤ r → (∀ i, (((nn i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        (((kk : ℝ) * r : ℝ) : WithTop ℝ) ≤ v h) :
    h ∈ valuativeLevel z (fun i => (nn i : ℝ)) kk := by
  by_cases h0 : h = 0
  · rw [h0]
    exact zero_mem _
  rw [valuativeLevel_iff_equation]
  have hBfg : (valuativeReesAlgebra z nn).FG := Subalgebra.fg_def.2
    ⟨_, (Set.finite_range fun i => C (z i) * T (-(nn i : ℤ))).insert (T 1), rfl⟩
  have : IsNoetherianRing (valuativeReesAlgebra z nn) := isNoetherianRing_of_fg hBfg
  have hι : Function.Injective (algebraMap A (valuativeReesAlgebra z nn)) := by
    intro y1 y2 hy
    have h2 := congrArg (fun f : valuativeReesAlgebra z nn => (f : A[T;T⁻¹]).coeff 0) hy
    have hc1 : ∀ y : A, ((algebraMap A (valuativeReesAlgebra z nn) y :
        valuativeReesAlgebra z nn) : A[T;T⁻¹]) = C y := fun y => by
      rw [C_eq_algebraMap]
      rfl
    simp only [hc1, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    exact h2
  have hK := IsFractionRing.injective (valuativeReesAlgebra z nn)
    (FractionRing (valuativeReesAlgebra z nn))
  set φ := algebraMap (valuativeReesAlgebra z nn) (FractionRing (valuativeReesAlgebra z nn))
    with hφdef
  set ι := algebraMap A (valuativeReesAlgebra z nn) with hιdef
  set T1 : valuativeReesAlgebra z nn := ⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    with hT1def
  have hT1 : T1 ≠ 0 := fun h1 => (isUnit_T 1).ne_zero (congrArg Subtype.val h1)
  have hφh : φ (ι h) ≠ 0 := (map_ne_zero_iff φ hK).2 ((map_ne_zero_iff ι hι).2 h0)
  set τ := φ T1 ^ kk / φ (ι h) with hτdef
  have hτh : τ * φ (ι h) = φ T1 ^ kk := div_mul_cancel₀ _ hφh
  set B' := Algebra.adjoin (valuativeReesAlgebra z nn) {τ} with hB'def
  have : IsNoetherianRing B' := isNoetherianRing_of_fg ⟨{τ}, by simp [B']⟩
  set τ' : B' := ⟨τ, Algebra.self_mem_adjoin_singleton _ τ⟩ with hτ'def
  set κ := algebraMap (valuativeReesAlgebra z nn) B' with hκdef
  set I : Ideal B' := Ideal.span (κ '' ((maximalIdeal A).map ι : Set (valuativeReesAlgebra z nn)) ∪
    {τ'}) with hIdef
  by_cases hI : I = ⊤
  · have h1 : (1 : B') ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨c0, hc0, d, P, hB⟩ := logBasicN_adjoin_eq hK ((maximalIdeal A).map ι) (ι h) T1 kk τ
      hτh h1
    have heq := logBasicN_coeff_eq z nn kk h d c0 P hB
    exact logBasicN_assemble z nn kk h d (logBasicN_coeff_mem_of_map z nn hc0 0) _
      (fun i => by
        have := logBasicN_rees_coeff z nn (P i).2 (-((kk * (i + 1) : ℕ) : ℤ))
        rwa [neg_neg, Int.toNat_natCast] at this) heq
  · exfalso
    have : IsDomain B' := Function.Injective.isDomain B'.val.toRingHom (fun x y hxy => Subtype.ext hxy)
    have hκi : Function.Injective κ := fun b1 b2 hb => hK (congrArg Subtype.val hb)
    refine logBasicN_val_case (κ.comp ι) (hκi.comp hι) z nn kk h h0 τ' (κ T1)
      (fun i => κ ⟨C (z i) * T (-(nn i : ℤ)), Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩) ?_ ((map_ne_zero_iff κ hκi).2 hT1) (fun i => ?_) I hI
      (fun μ hμ => Ideal.subset_span (Or.inl ⟨ι μ, Ideal.mem_map_of_mem _ hμ, rfl⟩))
      (Ideal.subset_span (Or.inr rfl)) hc
    · apply Subtype.ext
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, RingHom.comp_apply]
      show φ (ι h) * τ = φ T1 ^ kk
      rw [mul_comm, hτh]
    · rw [RingHom.comp_apply, ← map_pow, ← map_mul]
      congr 1
      apply Subtype.ext
      show ((ι (z i) : valuativeReesAlgebra z nn) : A[T;T⁻¹]) = C (z i) * T (-(nn i : ℤ)) * T 1 ^ nn i
      rw [T_pow, mul_one, mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one, C_eq_algebraMap]
      rfl

end CoreN

private theorem logBasicN_reduced {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {k : ℕ} (z : Fin k → R) (nn : Fin k → ℕ) (kk : ℕ) (h : R)
    (hc : ∀ v : RealValuation R, v.supp ∈ minimalPrimes R → (∀ y, 0 ≤ v y) →
      (∀ y ∈ maximalIdeal R, 0 < v y) → ∀ r : ℝ, 0 ≤ r →
        (∀ i, (((nn i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) → (((kk : ℝ) * r : ℝ) : WithTop ℝ) ≤ v h) :
    h ∈ valuativeLevel z (fun i => (nn i : ℝ)) kk := by
  intro v hv h0 r hr hz
  set P := v.supp with hPdef
  have hPp : P.IsPrime := hv.1.1
  have hPtop : P ≠ ⊤ := hPp.ne_top
  let π := Ideal.Quotient.mk P
  have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hPtop
  have : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have hPm : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hPtop
  have hπm : ∀ y ∈ maximalIdeal R, π y ∈ maximalIdeal (R ⧸ P) := by
    intro y hy hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
    have h1 : y * w' - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
      show π y * π w' - 1 = 0
      rw [hw, sub_self]
    have h2 : (1 : R) ∈ maximalIdeal R := by
      have := sub_mem (Ideal.mul_mem_right w' _ hy) (hPm h1)
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hA : π h ∈ valuativeLevel (fun i => π (z i)) (fun i => (nn i : ℝ)) kk := by
    refine logBasicN_core (fun i => π (z i)) nn kk (π h) fun u hu0 hunn hupos ρ hρ hzu => ?_
    have hsupp : (u.comap π).supp = P := by
      rw [AddValuation.comap_supp, hu0, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hc (u.comap π) (by rw [hsupp]; exact hv) (fun y => hunn _)
      (fun y hy => hupos _ (hπm y hy)) ρ hρ hzu
  let vb := v.onQuot (le_refl P)
  have hvb : ∀ y, vb (π y) = v y := fun y => by
    rw [← AddValuation.onQuot_comap_eq v (le_refl P)]
    rfl
  have hvbsupp : vb.supp ∈ minimalPrimes (R ⧸ P) := by
    rw [AddValuation.supp_quot, Ideal.map_quotient_self, IsDomain.minimalPrimes_eq_singleton_bot]
    rfl
  have hvbnn : ∀ y, 0 ≤ vb y := by
    intro y
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hvb]
    exact h0 y'
  have := hA vb hvbsupp hvbnn r hr (fun i => by rw [hvb]; exact hz i)
  rwa [hvb] at this

private theorem logBasicN_nat_of_rat (q : ℚ) (hq : 0 ≤ q) {N : ℕ} (hN : q.den ∣ N) :
    ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (q : ℝ) := by
  obtain ⟨c, rfl⟩ := hN
  have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq
  refine ⟨c * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by rw [Int.toNat_of_nonneg hnum]
  have h2 : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
  have h3 : ((c * q.num.toNat : ℕ) : ℚ) = ((q.den * c : ℕ) : ℚ) * q := by
    push_cast
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1, ← h2]
    ring
  exact_mod_cast h3

private theorem logBasicN_centred {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (_hz : ∀ i, z i ∈ maximalIdeal R)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : ℝ) (h : R) :
    h ∈ valuativeLevel z ω a ↔
      ∀ v : RealValuation R, v.supp ∈ minimalPrimes R → (∀ y, 0 ≤ v y) →
        (∀ y ∈ maximalIdeal R, 0 < v y) → ∀ r : ℝ, 0 ≤ r →
          (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) → ((a * r : ℝ) : WithTop ℝ) ≤ v h := by
  constructor
  · intro hh v hv h0 _ r hr hzv
    exact hh v hv h0 r hr hzv
  intro hcent v hv h0 r hr hzv
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have hlt' : t < a * r := by exact_mod_cast hlt
  have ht0 : 0 ≤ t := by
    have := h0 h
    rw [← ht] at this
    exact_mod_cast this
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hlt'
      linarith
  have ha : 0 < a := by
    by_contra ha
    push Not at ha
    nlinarith
  set r' := (t / a + r) / 2 with hr'def
  have htar : t / a < r := by rw [div_lt_iff₀ ha]; linarith
  have hr'1 : t / a < r' := by rw [hr'def]; linarith
  have hr'2 : r' < r := by rw [hr'def]; linarith
  have hr'0 : 0 < r' := lt_of_le_of_lt (div_nonneg ht0 ha.le) hr'1
  have htr' : t / r' < a := by
    rw [div_lt_iff₀ hr'0]
    rw [div_lt_iff₀ ha] at hr'1
    linarith
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn htr'
  have hb0 : (0 : ℝ) ≤ b := le_trans (div_nonneg ht0 hr'0.le) hb1.le
  have hbt : t < b * r' := by
    rw [div_lt_iff₀ hr'0] at hb1
    linarith
  have hq : ∀ i, ∃ q : ℚ, 0 ≤ q ∧ ω i ≤ q ∧ (((q : ℝ) * r' : ℝ) : WithTop ℝ) ≤ v (z i) := by
    intro i
    rcases (hω i).lt_or_eq with hωi | hωi
    · by_cases hvz : v (z i) = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (ω i)
        exact ⟨q, by exact_mod_cast (hω i).trans hq.le, hq.le, by rw [hvz]; exact le_top⟩
      · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hvz
        have hc1 := hzv i
        rw [← hc] at hc1 ⊢
        have hc2 : ω i * r ≤ c := by exact_mod_cast hc1
        have hc3 : ω i < c / r' := by
          rw [lt_div_iff₀ hr'0]
          nlinarith
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc3
        refine ⟨q, by exact_mod_cast (hω i).trans hq1.le, hq1.le, ?_⟩
        rw [lt_div_iff₀ hr'0] at hq2
        exact_mod_cast hq2.le
    · refine ⟨0, le_rfl, by rw [← hωi]; simp, ?_⟩
      simpa using h0 (z i)
  choose q hq0 hq1 hq2 using hq
  set N : ℕ := b.den * ∏ i, (q i).den with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Nat.mul_pos b.den_pos (Finset.prod_pos fun i _ => (q i).den_pos)
    exact_mod_cast this
  have hnn : ∀ i, ∃ m : ℕ, (m : ℝ) = (N : ℝ) * (q i : ℝ) := fun i =>
    logBasicN_nat_of_rat (q i) (hq0 i)
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
  choose nn hnn using hnn
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, (kk : ℝ) = (N : ℝ) * (b : ℝ) :=
    logBasicN_nat_of_rat b (by exact_mod_cast hb0) (dvd_mul_right b.den _)
  have hmem : h ∈ valuativeLevel z (fun i => (nn i : ℝ)) kk := by
    refine logBasicN_reduced z nn kk h fun u hu hunn hupos ρ hρ hzu => ?_
    have h1 := hcent u hu hunn hupos (N * ρ) (mul_nonneg hNpos.le hρ) (fun i => by
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hzu i)
      rw [hnn i]
      nlinarith [mul_le_mul_of_nonneg_right (hq1 i) (mul_nonneg hNpos.le hρ)])
    refine le_trans (WithTop.coe_le_coe.2 ?_) h1
    rw [hkk]
    have hb2' : (b : ℝ) ≤ a := hb2.le
    nlinarith [mul_le_mul_of_nonneg_right hb2' (mul_nonneg hNpos.le hρ)]
  have h2 := hmem v hv h0 (r' / N) (div_nonneg hr'0.le hNpos.le) (fun i => by
    refine le_trans (WithTop.coe_le_coe.2 (le_of_eq ?_)) (hq2 i)
    show (nn i : ℝ) * (r' / N) = _
    rw [hnn i]
    field_simp)
  rw [← ht, WithTop.coe_le_coe, hkk] at h2
  have e : (N : ℝ) * b * (r' / N) = b * r' := by field_simp
  rw [e] at h2
  linarith

private theorem logBasicN_le_of_forall_lt {a ρ : ℝ} {V : WithTop ℝ} (hV : 0 ≤ V) (hρ : 0 ≤ ρ)
    (h : ∀ ρ', 0 ≤ ρ' → ρ' < ρ → ((a * ρ' : ℝ) : WithTop ℝ) ≤ V) :
    ((a * ρ : ℝ) : WithTop ℝ) ≤ V := by
  by_cases hVt : V = ⊤
  · rw [hVt]
    exact le_top
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 hVt
  have ht0 : 0 ≤ t := by exact_mod_cast hV
  rw [WithTop.coe_le_coe]
  by_contra hlt
  push Not at hlt
  have hρ0 : 0 < ρ := by
    rcases hρ.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hlt
      linarith
  have ha : 0 < a := by
    by_contra ha
    push Not at ha
    nlinarith
  have h1 : t / a < ρ := by rw [div_lt_iff₀ ha]; linarith
  have h2 : 0 ≤ t / a := div_nonneg ht0 ha.le
  have h3 := h ((t / a + ρ) / 2) (by linarith) (by linarith)
  rw [WithTop.coe_le_coe] at h3
  have h4 : a * (t / a) = t := by field_simp
  nlinarith

private theorem logBasicN_iInf {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (hz : ∀ i, z i ∈ maximalIdeal R)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (r : ℝ) :
    valuativeLevel z ω r = ⨅ (ω' : Fin n → ℝ) (_ : ∀ i, ω i < ω' i), valuativeLevel z ω' r := by
  apply le_antisymm
  · exact le_iInf₂ fun ω' hω' => logBasicN_level_mono z (fun i => (hω' i).le) r
  intro g hg
  simp only [Submodule.mem_iInf] at hg
  rw [logBasicN_centred z hz ω hω r g]
  intro v hv h0 hpos ρ hρ hzv
  refine logBasicN_le_of_forall_lt (h0 g) hρ fun ρ' hρ'0 hρ' => ?_
  have hc : ∀ i, ∃ c : ℝ, ω i < c ∧ ((c * ρ' : ℝ) : WithTop ℝ) ≤ v (z i) := by
    intro i
    by_cases hvz : v (z i) = ⊤
    · exact ⟨ω i + 1, by linarith, by rw [hvz]; exact le_top⟩
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 hvz
    have he0 : 0 < e := by
      have := hpos (z i) (hz i)
      rw [← he] at this
      exact_mod_cast this
    have he1 : ω i * ρ ≤ e := by
      have := hzv i
      rw [← he] at this
      exact_mod_cast this
    have he2 : ω i * ρ' < e := by
      rcases (hω i).lt_or_eq with h1 | h1
      · have : ω i * ρ' < ω i * ρ := mul_lt_mul_of_pos_left hρ' h1
        linarith
      · rw [← h1, zero_mul]
        exact he0
    set δ := (e - ω i * ρ') / (ρ' + 1) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
    have hδ1 : δ * (ρ' + 1) = e - ω i * ρ' := div_mul_cancel₀ _ (by linarith)
    refine ⟨ω i + δ, by linarith, ?_⟩
    rw [← he, WithTop.coe_le_coe]
    nlinarith
  choose c hc1 hc2 using hc
  exact hg c hc1 v hv h0 ρ' hρ'0 hc2

private theorem logBasicN_II_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {k : ℕ}
    (z : Fin k → R) (nn : Fin k → ℕ) (d : ℕ) :
    valuativeMonomialIdeal (fun i => φ (z i)) nn d = (valuativeMonomialIdeal z nn d).map φ := by
  unfold valuativeMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨∏ i, z i ^ β i, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp [map_prod, map_pow]⟩

private theorem logBasicN_II_val {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R) (nn : Fin k → ℕ)
    (v : RealValuation R) (h0 : ∀ y, 0 ≤ v y) {s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ j, (((nn j : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (z j)) {d : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z nn d) : (((d : ℝ) * s : ℝ) : WithTop ℝ) ≤ v c := by
  have hmono : ∀ (β : Fin k → ℕ) (S : Finset (Fin k)),
      (((∑ j ∈ S, (nn j * β j : ℕ) : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ S, z j ^ β j) := by
    intro β S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
        WithTop.coe_add]
      refine add_le_add ?_ ih
      have h1 : ((((nn j * β j : ℕ) : ℝ) * s : ℝ) : WithTop ℝ) =
          β j • (((nn j : ℝ) * s : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        congr 1
        push_cast
        ring
      rw [h1]
      exact nsmul_le_nsmul_right (hz j) _
  unfold valuativeMonomialIdeal at hc
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine le_trans ?_ (hmono β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hs)
    exact_mod_cast hβ
  | zero => simp
  | add y y' _ _ hy hy' => exact le_trans (le_min hy hy') (v.map_add y y')
  | smul c y _ hy =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hy

private theorem logBasicN_span_val {R : Type*} [CommRing R] {s : ℕ} (e : Fin s → R)
    (v : RealValuation R) (h0 : ∀ y, 0 ≤ v y) {B : WithTop ℝ} (hE : ∀ j, B ≤ v (e j)) {y : R}
    (hy : y ∈ Ideal.span (Set.range e)) : B ≤ v y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact hE j
  | zero => simp
  | add y y' _ _ hy hy' => exact le_trans (le_min hy hy') (v.map_add y y')
  | smul c y _ hy =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hy

end LogBasicNHelpers

theorem logLevel_iff_centred {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (hz : ∀ i, z i ∈ maximalIdeal R)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : ℝ) (h : R) :
    h ∈ valuativeLevel z ω a ↔
      ∀ v : RealValuation R, v.supp ∈ minimalPrimes R → (∀ y, 0 ≤ v y) →
        (∀ y ∈ maximalIdeal R, 0 < v y) → ∀ r : ℝ, 0 ≤ r →
          (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) → ((a * r : ℝ) : WithTop ℝ) ≤ v h :=
  logBasicN_centred z hz ω hω a h

theorem logLocal_exists_dominating (A : Type*) [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ∃ v : RealValuation A, v.supp = ⊥ ∧ (∀ y, 0 ≤ v y) ∧ ∀ y ∈ maximalIdeal A, 0 < v y :=
  logBasicN_dominating A

section LogBasicNLength

open scoped Pointwise

section LenN

variable {A : Type*} [CommRing A]

private theorem logBasicN_len_tower {M : Type*} [AddCommGroup M] [Module A M] (N N' : Submodule A M)
    (h : N ≤ N') : Module.length A (M ⧸ N) =
      Module.length A (N' ⧸ N.comap N'.subtype) + Module.length A (M ⧸ N') := by
  refine Module.length_eq_add_of_exact (Submodule.mapQ (N.comap N'.subtype) N N'.subtype le_rfl)
    (Submodule.mapQ N N' LinearMap.id h) ?_ ?_ ?_
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hxy
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simpa using hxy
  · intro y
    induction y using Submodule.Quotient.induction_on with | H m => ?_
    exact ⟨Submodule.Quotient.mk m, by rw [Submodule.mapQ_apply, LinearMap.id_apply]⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | H m => ?_
    rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hm
      exact ⟨Submodule.Quotient.mk ⟨m, hm⟩, by rw [Submodule.mapQ_apply]; rfl⟩
    · rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with | H x => ?_
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hz
      have := N'.sub_mem x.2 (h hz)
      simpa using this

variable [IsDomain A]

private theorem logBasicN_len_seqT (I : Ideal A) {T : A} (hT : T ≠ 0) :
    Module.length A (A ⧸ (T • (I : Submodule A A))) =
      Module.length A (A ⧸ (I : Submodule A A)) + Module.length A (A ⧸ Ideal.span {T}) := by
  set TI : Submodule A A := T • (I : Submodule A A)
  have hTS : TI ≤ Ideal.span {T} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self T)
  have hle : (I : Submodule A A) ≤ TI.comap (LinearMap.mulLeft A T) := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨x, hx, rfl⟩
  refine Module.length_eq_add_of_exact (Submodule.mapQ (I : Submodule A A) TI
    (LinearMap.mulLeft A T) hle) (Submodule.mapQ TI (Ideal.span {T}) LinearMap.id hTS) ?_ ?_ ?_
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | H x => ?_
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_sub] at hxy
    rw [Submodule.Quotient.eq]
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxy
    have e : T * z = T * (x - y) := hzx
    rwa [← mul_left_cancel₀ hT e]
  · intro y
    induction y using Submodule.Quotient.induction_on with | H m => ?_
    exact ⟨Submodule.Quotient.mk m, by rw [Submodule.mapQ_apply, LinearMap.id_apply]⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | H m => ?_
    rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hm
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hm
      exact ⟨Submodule.Quotient.mk a, by rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, mul_comm]⟩
    · rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with | H x => ?_
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq, LinearMap.mulLeft_apply] at hz
      have h1 : T * x ∈ Ideal.span {T} := Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self T)
      have := (Ideal.span {T}).sub_mem h1 (hTS hz)
      simpa using this

private theorem logBasicN_len_fin [IsNoetherianRing A] (hA : ringKrullDim A = 1) {c : A} (hc : c ≠ 0) :
    Module.length A (A ⧸ Ideal.span {c}) ≠ ⊤ := by
  have hdim : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hA]; rfl)
  set R' := A ⧸ Ideal.span {c}
  have h0 : Ring.KrullDimLE 0 R' := by
    rw [Ring.krullDimLE_zero_iff]
    intro Q hQ
    set P := Q.comap (Ideal.Quotient.mk (Ideal.span {c}))
    have hPp : P.IsPrime := Ideal.comap_isPrime _ Q
    have hcP : c ∈ P := by
      show Ideal.Quotient.mk _ c ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)]
      exact Q.zero_mem
    have hP0 : P ≠ ⊥ := fun h => hc (by rw [h] at hcP; exact (Ideal.mem_bot.1 hcP))
    have hPm : P.IsMaximal := hPp.isMaximal_of_ne_bot hP0
    have hk : RingHom.ker (Ideal.Quotient.mk (Ideal.span {c})) ≤ P := by
      rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
      exact hcP
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  have : IsArtinianRing R' := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  rw [Module.length_eq_of_surjective (R := R') (M := R') Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

private theorem logBasicN_len_ideal [IsNoetherianRing A] (hA : ringKrullDim A = 1) {T : A} (hT : T ≠ 0)
    (I : Ideal A) :
    Module.length A (I ⧸ (T • ⊤ : Submodule A I)) ≤ Module.length A (A ⧸ Ideal.span {T}) := by
  by_cases hI : I = ⊥
  · subst hI
    have : Subsingleton ((⊥ : Ideal A) ⧸ (T • ⊤ : Submodule A (⊥ : Ideal A))) := by
      have : Subsingleton (⊥ : Ideal A) := Submodule.subsingleton_iff_eq_bot.2 rfl
      infer_instance
    rw [Module.length_eq_zero]
    exact zero_le
  obtain ⟨c, hcI, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  set TI : Submodule A A := T • (I : Submodule A A)
  have hTI : TI ≤ I := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact Ideal.mul_mem_left _ T hy
  have hTS : TI ≤ Ideal.span {T} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self T)
  have h1 := logBasicN_len_tower TI (I : Submodule A A) hTI
  have h2 := logBasicN_len_seqT I hT
  have hcomap : TI.comap (I : Submodule A A).subtype = (T • ⊤ : Submodule A I) := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, hy⟩, Submodule.mem_top, Subtype.ext ?_⟩
      exact hyx
    · rintro ⟨y, _, rfl⟩
      exact ⟨y, y.2, rfl⟩
  rw [hcomap] at h1
  have hfin : Module.length A (A ⧸ (I : Submodule A A)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (logBasicN_len_fin hA hc0) ?_
    refine Module.length_le_of_surjective (Submodule.mapQ (Ideal.span {c}) I LinearMap.id ?_)
      ?_
    · rw [Submodule.comap_id]
      exact (Ideal.span_singleton_le_iff_mem _).2 hcI
    · intro y
      induction y using Submodule.Quotient.induction_on with | H m => ?_
      exact ⟨Submodule.Quotient.mk m, by rw [Submodule.mapQ_apply, LinearMap.id_apply]⟩
  have h3 : Module.length A (I ⧸ (T • ⊤ : Submodule A I)) + Module.length A (A ⧸ (I : Submodule A A)) =
      Module.length A (A ⧸ Ideal.span {T}) + Module.length A (A ⧸ (I : Submodule A A)) := by
    rw [← h1, h2, add_comm]
  exact le_of_eq (WithTop.add_right_cancel hfin h3)

private theorem logBasicN_len_le_of_fg {W : Type*} [AddCommGroup W] [Module A W] {L : ℕ∞}
    (h : ∀ F : Submodule A W, F.FG → Module.length A F ≤ L) : Module.length A W ≤ L := by
  rw [Module.length_eq_height]
  apply Order.height_le
  intro p _
  have hw : ∀ k : Fin p.length, ∃ y, y ∈ p k.succ ∧ y ∉ p k.castSucc := fun k =>
    SetLike.exists_of_lt (p.strictMono (show k.castSucc < k.succ from Fin.castSucc_lt_succ))
  choose y hy1 hy2 using hw
  set F := Submodule.span A (Set.range y)
  have hF : F.FG := Submodule.fg_span (Set.finite_range y)
  have hmono : StrictMono fun k => (p k).comap F.subtype := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    refine lt_of_le_of_ne (Submodule.comap_mono (p.strictMono (show k.castSucc < k.succ from Fin.castSucc_lt_succ)).le)
      fun heq => hy2 k ?_
    have h1 : (⟨y k, Submodule.subset_span ⟨k, rfl⟩⟩ : F) ∈ (p k.succ).comap F.subtype := hy1 k
    rw [← heq] at h1
    exact h1
  let q : LTSeries (Submodule A F) := LTSeries.mk p.length _ hmono
  calc (p.length : ℕ∞) = q.length := rfl
    _ ≤ Order.height (⊤ : Submodule A F) := Order.length_le_height le_top
    _ = Module.length A F := by rw [Module.length_eq_height]
    _ ≤ L := h F hF

private theorem logBasicN_length [IsNoetherianRing A] {K : Type*} (hA : ringKrullDim A = 1) [Field K]
    [Algebra A K] [IsFractionRing A K] (V : Subalgebra A K) {T : A} (hT : T ≠ 0) :
    Module.length A (V ⧸ Ideal.span {algebraMap A V T}) ≤
      Module.length A (A ⧸ Ideal.span {T}) := by
  set J : Ideal V := Ideal.span {algebraMap A V T}
  let mk : V →ₗ[A] V ⧸ J := (Ideal.Quotient.mkₐ A J).toLinearMap
  have hmk : ∀ v : V, mk v = Ideal.Quotient.mk J v := fun v => rfl
  apply logBasicN_len_le_of_fg
  intro F hF
  obtain ⟨S, hS⟩ := hF
  have hlift : ∀ w : V ⧸ J, ∃ v : V, mk v = w := fun w => Ideal.Quotient.mk_surjective w
  choose lv hlv using hlift
  obtain ⟨⟨d, hd⟩, hdint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (S.image fun w => (lv w : K))
  have hd0 : algebraMap A K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hint : ∀ w ∈ S, ∃ a : A, algebraMap A K a = algebraMap A K d * (lv w : K) := by
    intro w hw
    obtain ⟨a, ha⟩ := hdint _ (Finset.mem_image_of_mem _ hw)
    refine ⟨a, ?_⟩
    rw [ha, Algebra.smul_def]
  choose! a ha using hint
  set I : Ideal A := Ideal.span ((S : Set (V ⧸ J)).image a)
  set c := (algebraMap A K d)⁻¹
  have hmem : ∀ x ∈ I, algebraMap A K x * c ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rw [ha w hw, mul_comm (algebraMap A K d), mul_assoc, mul_inv_cancel₀ hd0, mul_one]
      exact (lv w).2
    | zero => rw [map_zero, zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact V.add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact V.mul_mem (V.algebraMap_mem r) hx
  let ψ : I →ₗ[A] V :=
    { toFun := fun x => ⟨algebraMap A K x * c, hmem x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp [add_mul])
      map_smul' := fun r x => Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
  let χ : I →ₗ[A] V ⧸ J := mk.comp ψ
  have hker : (T • ⊤ : Submodule A I) ≤ LinearMap.ker χ := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [LinearMap.mem_ker, map_smul]
    show T • mk (ψ y) = 0
    rw [← map_smul, hmk, Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let χ' := (T • ⊤ : Submodule A I).liftQ χ hker
  have hFle : F ≤ LinearMap.range χ' := by
    rw [← hS, Submodule.span_le]
    intro w hw
    have haI : a w ∈ I := Ideal.subset_span ⟨w, hw, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨a w, haI⟩, ?_⟩
    rw [Submodule.liftQ_apply]
    show mk (ψ ⟨a w, haI⟩) = w
    conv_rhs => rw [← hlv w]
    congr 1
    apply Subtype.ext
    show algebraMap A K (a w) * c = lv w
    rw [ha w hw, mul_comm (algebraMap A K d), mul_assoc, mul_inv_cancel₀ hd0, mul_one]
  calc Module.length A F ≤ Module.length A (LinearMap.range χ') :=
        Module.length_le_of_injective (Submodule.inclusion hFle) (Submodule.inclusion_injective _)
    _ ≤ Module.length A (I ⧸ (T • ⊤ : Submodule A I)) :=
        Module.length_le_of_surjective χ'.rangeRestrict (LinearMap.surjective_rangeRestrict _)
    _ ≤ _ := logBasicN_len_ideal hA hT I

end LenN

end LogBasicNLength

theorem logLength_le {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hA : ringKrullDim A = 1) [Field K] [Algebra A K] [IsFractionRing A K] (V : Subalgebra A K)
    {T : A} (hT : T ≠ 0) :
    Module.length A (V ⧸ Ideal.span {algebraMap A V T}) ≤
      Module.length A (A ⧸ Ideal.span {T}) :=
  logBasicN_length hA V hT

section LogBasicNDimension

open Polynomial

private theorem logBasicN_one_le_height {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    [I.IsPrime] (hI : I ≠ ⊥) : 1 ≤ I.height := by
  have h := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal R)) (J := I)
    (bot_lt_iff_ne_bot.2 hI)
  rwa [Ideal.height_bot, zero_add] at h

private theorem logBasicN_oneGen_ge {A B : Type u} [CommRing A] [CommRing B] [IsDomain A]
    [IsDomain B] [IsNoetherianRing A] (hA : IsUniversallyCatenaryRing A) [Algebra A B]
    [FaithfulSMul A B] (y : B) (hy : Algebra.adjoin A {y} = ⊤) (x : Ideal A) (q : Ideal B)
    [x.IsPrime] [q.IsPrime] [q.LiesOver x] :
    x.height + (Algebra.trdeg A B).toENat ≤ q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat := by
  classical
  let φ : A[X] →ₐ[A] B := aeval y
  have hφ : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact hy
  let Q : Ideal A[X] := q.comap (φ : A[X] →+* B)
  have hQ : ∀ g : A[X], g ∈ Q ↔ aeval y g ∈ q := fun g => Iff.rfl
  have hx : ∀ a : A, a ∈ x ↔ algebraMap A B a ∈ q := fun a => Ideal.mem_of_liesOver q x a
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have : Q.LiesOver x := ⟨by
    ext a
    change a ∈ x ↔ aeval y (algebraMap A A[X] a) ∈ q
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, aeval_C, ← hx]⟩
  have hGD := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown x Q
  have hle : x.map (algebraMap A A[X]) ≤ Q := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, hQ, Polynomial.algebraMap_apply, aeval_C]
    exact (hx a).mp ha
  set Q' : Ideal (A[X] ⧸ x.map (algebraMap A A[X])) :=
    Q.map (Ideal.Quotient.mk (x.map (algebraMap A A[X]))) with hQ'def
  have : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  let e : (A ⧸ x)[X] ≃+* (A[X] ⧸ x.map (algebraMap A A[X])) :=
    x.polynomialQuotientEquivQuotientPolynomial
  have key : ∀ g : A[X], e (g.map (Ideal.Quotient.mk x)) ∈ Q' ↔ g ∈ Q := by
    intro g
    rw [show e (g.map (Ideal.Quotient.mk x)) = Ideal.Quotient.mk (x.map (algebraMap A A[X])) g from
      x.polynomialQuotientEquivQuotientPolynomial_map_mk g]
    exact Ideal.mem_quotient_iff_mem hle
  let Q'' : Ideal (A ⧸ x)[X] := Q'.comap e
  have : Q''.IsPrime := Ideal.comap_isPrime _ _
  have hQ'ht : Q'.height = Q''.height := (RingEquiv.height_comap e Q').symm
  let yb : B ⧸ q := Ideal.Quotient.mk q y
  have hyb : ∀ g : A[X], aeval yb (g.map (Ideal.Quotient.mk x)) = Ideal.Quotient.mk q (aeval y g) := by
    intro g
    rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_map_algebraMap]
    change aeval (Ideal.Quotient.mkₐ A q y) g = _
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk]
  have hTA1 : (Algebra.trdeg A B).toENat ≤ 1 := by
    have : Algebra.IsAlgebraic (Algebra.adjoin A {y}) B := by
      constructor
      intro z
      have hz : z ∈ Algebra.adjoin A {y} := hy ▸ Algebra.mem_top
      exact isAlgebraic_algebraMap (R := Algebra.adjoin A {y}) (A := B) ⟨z, hz⟩
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk A ({y} : Set B)
    rw [Cardinal.mk_singleton] at h
    have h' := OrderHomClass.mono Cardinal.toENat h
    rwa [map_one] at h'
  have hTA0 : RingHom.ker (φ : A[X] →+* B) ≠ ⊥ → (Algebra.trdeg A B).toENat = 0 := by
    intro hker
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have halg : IsAlgebraic A y := ⟨g, hg0, hg⟩
    have : Algebra.IsAlgebraic A B := by
      constructor
      intro z
      exact Algebra.isAlgebraic_adjoin_singleton_iff.mpr halg z (hy ▸ Algebra.mem_top)
    rw [trdeg_eq_zero, map_zero]
  have hkerC : (RingHom.ker (φ : A[X] →+* B)).comap (C : A →+* A[X]) = ⊥ := by
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    change aeval y (C a) = 0 ↔ a = 0
    rw [aeval_C]
    exact ⟨fun h => FaithfulSMul.algebraMap_injective A B (by rw [h, map_zero]),
      fun h => by rw [h, map_zero]⟩
  have hcat : (RingHom.ker (φ : A[X] →+* B)) ≠ ⊥ → Q.height ≤ 1 + q.height := by
    intro _
    have : (RingHom.ker (φ : A[X] →+* B)).IsPrime := RingHom.ker_isPrime _
    have hC : IsCatenaryRing A[X] := hA A[X]
    have h1 := catenaryHeight_comap hC (φ : A[X] →+* B) hφ q
    have h2 : (RingHom.ker (φ : A[X] →+* B)).height ≤ 1 :=
      Excellent.dimensionInequality_height_le_one _ hkerC
    calc Q.height = (RingHom.ker (φ : A[X] →+* B)).height + q.height := h1
      _ ≤ 1 + q.height := add_le_add h2 le_rfl
  have hbij : RingHom.ker (φ : A[X] →+* B) = ⊥ → Q.height = q.height := by
    intro hker
    have hinj : Function.Injective (φ : A[X] →+* B) := (RingHom.injective_iff_ker_eq_bot _).2 hker
    let e2 := RingEquiv.ofBijective (φ : A[X] →+* B) ⟨hinj, hφ⟩
    exact RingEquiv.height_comap e2 q
  by_cases hQb : Q'' = ⊥
  · have hQx : Q.height = x.height := by
      rw [hGD]
      change x.height + Q'.height = x.height
      rw [hQ'ht, hQb, Ideal.height_bot, add_zero]
    have hT1 : 1 ≤ (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat := by
      have htr : Transcendental (A ⧸ x) yb := by
        rw [transcendental_iff]
        intro g hg
        obtain ⟨g', rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g
        rw [hyb, Ideal.Quotient.eq_zero_iff_mem] at hg
        have h1 : e (g'.map (Ideal.Quotient.mk x)) ∈ Q' := (key g').2 ((hQ g').2 hg)
        have h2 : g'.map (Ideal.Quotient.mk x) ∈ Q'' := h1
        rw [hQb, Ideal.mem_bot] at h2
        exact h2
      have : Algebra.Transcendental (A ⧸ x) (B ⧸ q) := ⟨⟨yb, htr⟩⟩
      have h := Cardinal.one_le_iff_pos.mpr (trdeg_pos (A ⧸ x) (B ⧸ q))
      have h' := OrderHomClass.mono Cardinal.toENat h
      rwa [map_one] at h'
    by_cases hker : RingHom.ker (φ : A[X] →+* B) = ⊥
    · calc x.height + (Algebra.trdeg A B).toENat ≤ x.height + 1 := add_le_add le_rfl hTA1
        _ = q.height + 1 := by rw [← hQx, hbij hker]
        _ ≤ _ := add_le_add le_rfl hT1
    · rw [hTA0 hker, add_zero]
      calc x.height = Q.height := hQx.symm
        _ ≤ 1 + q.height := hcat hker
        _ = q.height + 1 := add_comm _ _
        _ ≤ _ := add_le_add le_rfl hT1
  · have hQx : x.height + 1 ≤ Q.height := by
      rw [hGD]
      refine add_le_add le_rfl ?_
      change 1 ≤ Q'.height
      rw [hQ'ht]
      exact logBasicN_one_le_height Q'' hQb
    by_cases hker : RingHom.ker (φ : A[X] →+* B) = ⊥
    · calc x.height + (Algebra.trdeg A B).toENat ≤ x.height + 1 := add_le_add le_rfl hTA1
        _ ≤ Q.height := hQx
        _ = q.height := hbij hker
        _ ≤ _ := le_self_add
    · rw [hTA0 hker, add_zero]
      have h2 : x.height + 1 ≤ q.height + 1 := by
        calc x.height + 1 ≤ Q.height := hQx
          _ ≤ 1 + q.height := hcat hker
          _ = q.height + 1 := add_comm _ _
      have h3 : x.height ≤ q.height := (WithTop.add_le_add_iff_right WithTop.one_ne_top).mp h2
      exact h3.trans le_self_add

private theorem logBasicN_finset_ge {B : Type u} [CommRing B] [IsDomain B] (s : Finset B) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra A B]
      [FaithfulSMul A B], IsUniversallyCatenaryRing A → Algebra.adjoin A (s : Set B) = ⊤ →
      ∀ (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime] [q.LiesOver x],
      x.height + (Algebra.trdeg A B).toENat ≤
        q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ _ _ _ hA hs x q _ _ _
    refine logBasicN_oneGen_ge hA (0 : B) ?_ x q
    rw [eq_top_iff, ← hs]
    exact Algebra.adjoin_mono (by simp)
  | insert y s hys ih =>
    intro A _ _ _ _ _ hA hs x q _ _ _
    let C : Subalgebra A B := Algebra.adjoin A {y}
    have : Algebra.FiniteType A C := ⟨(Subalgebra.fg_top _).mpr ⟨{y}, by simp [C]⟩⟩
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
    have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr
      (fun a b h => FaithfulSMul.algebraMap_injective A B (congrArg Subtype.val h))
    have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr
      Subtype.val_injective
    have hC : IsUniversallyCatenaryRing C := Excellent.finiteTypeStable_universallyCatenary hA
    have hsC : Algebra.adjoin C (s : Set B) = ⊤ := by
      have h := Algebra.adjoin_union_eq_adjoin_adjoin A {y} (s : Set B)
      rw [← Set.insert_eq, ← Finset.coe_insert, hs] at h
      apply Subalgebra.restrictScalars_injective A
      rw [← h, Subalgebra.restrictScalars_top]
    let qC : Ideal C := q.under C
    have hxC : x = qC.under A := by
      rw [Ideal.under_under, ← Ideal.LiesOver.over (P := q) (p := x)]
    have : qC.LiesOver x := ⟨hxC⟩
    have : IsScalarTower (A ⧸ x) (C ⧸ qC) (B ⧸ q) := IsScalarTower.of_algebraMap_eq (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [Ideal.Quotient.algebraMap_mk_of_liesOver]
      rw [IsScalarTower.algebraMap_apply A C B])
    have h1 := ih C hC hsC qC q
    have hgen : Algebra.adjoin A {(⟨y, Algebra.self_mem_adjoin_singleton A y⟩ : C)} = ⊤ := by
      apply Subalgebra.map_injective (f := C.val) Subtype.val_injective
      rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
      rfl
    have h2 := logBasicN_oneGen_ge (A := A) (B := C) hA _ hgen x qC
    have htow : Algebra.trdeg (A ⧸ x) (C ⧸ qC) + Algebra.trdeg (C ⧸ qC) (B ⧸ q) =
        Algebra.trdeg (A ⧸ x) (B ⧸ q) := trdeg_add_eq _ _
    have htow2 : Algebra.trdeg A C + Algebra.trdeg C B = Algebra.trdeg A B := trdeg_add_eq _ _
    calc x.height + (Algebra.trdeg A B).toENat
        = (x.height + (Algebra.trdeg A C).toENat) + (Algebra.trdeg C B).toENat := by
          rw [← htow2, map_add, add_assoc]
      _ ≤ (qC.height + (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat) + (Algebra.trdeg C B).toENat :=
          add_le_add h2 le_rfl
      _ = (qC.height + (Algebra.trdeg C B).toENat) + (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat := by
          ac_rfl
      _ ≤ (q.height + (Algebra.trdeg (C ⧸ qC) (B ⧸ q)).toENat) +
            (Algebra.trdeg (A ⧸ x) (C ⧸ qC)).toENat := add_le_add h1 le_rfl
      _ = q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat := by
          rw [← htow, map_add]
          ac_rfl

private theorem logBasicN_DF {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B]
    (hA : IsUniversallyCatenaryRing A) (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime]
    [q.LiesOver x] :
    q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat = x.height + (Algebra.trdeg A B).toENat := by
  refine le_antisymm (Excellent.dimensionInequality x q) ?_
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  exact logBasicN_finset_ge s A hA hs x q

end LogBasicNDimension

theorem logDimensionFormula {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsNoetherianRing A] [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B]
    (hA : IsUniversallyCatenaryRing A) (x : Ideal A) (q : Ideal B) [x.IsPrime] [q.IsPrime]
    [q.LiesOver x] :
    q.height + (Algebra.trdeg (A ⧸ x) (B ⧸ q)).toENat = x.height + (Algebra.trdeg A B).toENat :=
  logBasicN_DF hA x q

end Valuations

section Germ

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logMu_eq_of_mem (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) {r : ℕ}
    (hr : r ∈ logMuRanks D e) : r = logMu D e := by
  rw [logMu, if_neg (Nat.pos_iff_ne_zero.mp hs)]
  exact logBasicMu_eq_of_mem hD hr (Nat.sInf_mem ⟨r, hr⟩)

private theorem logBasicNb3_span_le (hD : IsLogGerm D e p₀ N₀) :
    Ideal.span (Set.range e) ≤ maximalIdeal D :=
  Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hD.mem_maximalIdeal j)

private theorem logBasicNb3_radical_le (hD : IsLogGerm D e p₀ N₀) :
    (Ideal.span (Set.range e)).radical ≤ maximalIdeal D :=
  (maximalIdeal.isMaximal D).isPrime.radical_le_iff.mpr (logBasicNb3_span_le hD)

private theorem logBasicNb3_radical_ne_top (hD : IsLogGerm D e p₀ N₀) :
    (Ideal.span (Set.range e)).radical ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top (logBasicNb3_radical_le hD)

private theorem logBasicNb3_nontrivial (hD : IsLogGerm D e p₀ N₀) : Nontrivial (logStratum D e) :=
  Ideal.Quotient.nontrivial_iff.mpr (logBasicNb3_radical_ne_top hD)

private theorem logBasicNb3_natCast_eq_zero (hD : IsLogGerm D e p₀ N₀) :
    ((ringChar (ResidueField D) : ℕ) : logStratum D e) = 0 := by
  rw [← map_natCast (logStratumMk D e), Ideal.Quotient.eq_zero_iff_mem]
  rcases hD.vertical with h | ⟨hs, h⟩
  · rw [h]
    exact Ideal.zero_mem _
  · refine Ideal.le_radical ?_
    exact (Ideal.span_singleton_le_iff_mem _).2 (h ⟨0, hs⟩) |>.trans
      (Ideal.span_mono (by rintro _ rfl; exact ⟨_, rfl⟩)) (Ideal.mem_span_singleton_self _)

private def logBasicNb3_residueMap (hD : IsLogGerm D e p₀ N₀) :
    let := logBasicNb3_nontrivial hD
    ResidueField D →+* ResidueField (logStratum D e) :=
  let := logBasicNb3_nontrivial hD
  Ideal.Quotient.lift (maximalIdeal D) ((residue (logStratum D e)).comp (logStratumMk D e))
    (fun a ha => by
      rw [RingHom.comp_apply, residue_eq_zero_iff,
        ← map_maximalIdeal_of_surjective (logStratumMk D e) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ha)

private theorem logBasicNb3_charP (hD : IsLogGerm D e p₀ N₀) :
    CharP (logStratum D e) (ringChar (ResidueField D)) := by
  have := logBasicNb3_nontrivial hD
  exact (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 (logBasicNb3_natCast_eq_zero hD)

private theorem logBasicNb3_charP_residue (hD : IsLogGerm D e p₀ N₀) :
    let := logBasicNb3_nontrivial hD
    CharP (ResidueField (logStratum D e)) (ringChar (ResidueField D)) := by
  let := logBasicNb3_nontrivial hD
  refine (CharP.charP_iff_prime_eq_zero hD.prime_residueChar).2 ?_
  rw [← map_natCast (residue (logStratum D e)), logBasicNb3_natCast_eq_zero hD, map_zero]

private theorem logBasicNb3_infinite_residue (hD : IsLogGerm D e p₀ N₀) :
    let := logBasicNb3_nontrivial hD
    Infinite (ResidueField (logStratum D e)) := by
  let := logBasicNb3_nontrivial hD
  have := hD.infinite_residueField
  exact Infinite.of_injective _ (logBasicNb3_residueMap hD).injective

private theorem logBasicNb3_isAdicComplete (hD : IsLogGerm D e p₀ N₀) :
    let := logBasicNb3_nontrivial hD
    IsAdicComplete (maximalIdeal (logStratum D e)) (logStratum D e) := by
  let := logBasicNb3_nontrivial hD
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  exact sepFinite_quotient_isAdicComplete _ (logBasicNb3_radical_ne_top hD)

private theorem logBasicNb3_cancel {a b : WithBot ℕ∞} {n : ℕ}
    (h : a + (n : WithBot ℕ∞) = b + (n : WithBot ℕ∞)) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    induction b using WithBot.recBotCoe with
    | bot => rfl
    | coe b =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_add] at h
      exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have h' : a + (n : ℕ∞) = b + (n : ℕ∞) := by exact_mod_cast h
      exact congrArg _ ((ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top n)) h')

private theorem logBasicNb3_dim (hD : IsLogGerm D e p₀ N₀) :
    ringKrullDim (logStratum D e) + (s : WithBot ℕ∞) = ringKrullDim D := by
  rw [← hD.dim_quotient, ringKrullDim_quotient, ringKrullDim_quotient,
    PrimeSpectrum.zeroLocus_radical]

private theorem logBasicNb3_dim_quotient (hD : IsLogGerm D e p₀ N₀)
    (hequi : ∀ Q ∈ (Ideal.span (Set.range e)).minimalPrimes,
      ringKrullDim (D ⧸ Q) + (s : WithBot ℕ∞) = ringKrullDim D)
    (P : Ideal (logStratum D e)) (hP : P ∈ minimalPrimes (logStratum D e)) :
    ringKrullDim (logStratum D e ⧸ P) = ringKrullDim (logStratum D e) := by
  set I := (Ideal.span (Set.range e)).radical with hI
  have hQ : P.comap (Ideal.Quotient.mk I) ∈ (Ideal.span (Set.range e)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_comap]
    exact ⟨P, hP, rfl⟩
  have hIQ : I ≤ P.comap (Ideal.Quotient.mk I) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact P.zero_mem
  have hmap : (P.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = P :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
  have e1 : ringKrullDim (logStratum D e ⧸ P) = ringKrullDim (D ⧸ P.comap (Ideal.Quotient.mk I)) := by
    have := DoubleQuot.quotQuotEquivQuotOfLE hIQ
    rw [hmap] at this
    exact ringKrullDim_eq_of_ringEquiv this
  apply logBasicNb3_cancel (n := s)
  rw [e1, hequi _ hQ, logBasicNb3_dim hD]

private theorem logBasicNb3_isClassDD_of (hD : IsLogGerm D e p₀ N₀)
    (hequi : ∀ Q ∈ (Ideal.span (Set.range e)).minimalPrimes,
      ringKrullDim (D ⧸ Q) + (s : WithBot ℕ∞) = ringKrullDim D) :
    ∃ _ : Nontrivial (logStratum D e), IsClassDD (logStratum D e) := by
  have hnt := logBasicNb3_nontrivial hD
  refine ⟨hnt, ?_⟩
  set S := logStratum D e
  set p := ringChar (ResidueField D) with hp
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have := hD.isNoetherianRing
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have : IsAdicComplete (maximalIdeal S) S := logBasicNb3_isAdicComplete hD
  have : CharP S p := logBasicNb3_charP hD
  have : CharP (ResidueField S) p := logBasicNb3_charP_residue hD
  have : IsReduced S := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  refine ⟨inferInstance, logBasicNb3_isAdicComplete hD, logBasicNb3_infinite_residue hD, ?_⟩
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := S)
  obtain ⟨T, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
  let t : Fin T.card → S := fun i => (T.equivFin.symm i : S)
  have hrange : Set.range t = (T : Set S) := by
    ext x
    refine ⟨?_, fun hx => ⟨T.equivFin ⟨x, hx⟩, by simp [t]⟩⟩
    rintro ⟨i, rfl⟩
    exact (T.equivFin.symm i).2
  have hspan_le : Ideal.span (T : Set S) ≤ maximalIdeal S := hmin.1.2
  have ht : ∀ i, t i ∈ maximalIdeal S := fun i =>
    hspan_le (Ideal.subset_span (T.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal S := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le) ?_
    refine le_trans ?_ (Ideal.sInf_minimalPrimes (I := Ideal.span (T : Set S))).le
    exact le_sInf fun q (hq : q ∈ (Ideal.span (T : Set S)).minimalPrimes) =>
      hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim S = (T.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal S) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  have : IsDomain (MvPowerSeries (Fin T.card) (ResidueField S)) := NoZeroDivisors.to_isDomain _
  have hV : ringKrullDim (MvPowerSeries (Fin T.card) (ResidueField S)) = (T.card : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPowerSeries, Fintype.card_fin]
  refine ⟨T.card, Φ, hproj, ?_⟩
  intro v d hvd
  by_contra hne
  obtain ⟨hv, hd⟩ := not_or.mp hne
  obtain ⟨P, hP, hdP⟩ : ∃ P ∈ minimalPrimes S, d ∉ P := by
    by_contra hall
    push Not at hall
    apply hd
    have hmem : d ∈ (⊥ : Ideal S).radical :=
      (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal S))).le (Ideal.mem_sInf.2 fun q hq => hall q hq)
    obtain ⟨k, hk⟩ := hmem
    exact IsReduced.eq_zero d ⟨k, Ideal.mem_bot.1 hk⟩
  have hPp : P.IsPrime := hP.1.1
  have hΦv : Φ v ∈ P := (hPp.mem_or_mem (by rw [hvd]; exact P.zero_mem)).resolve_right hdP
  have hq : P.comap Φ ≠ ⊥ := fun h => hv (by
    have : v ∈ P.comap Φ := hΦv
    rwa [h, Ideal.mem_bot] at this)
  let θ := Ideal.quotientMap P Φ le_rfl
  have hθinj : Function.Injective θ := Ideal.quotientMap_injective
  have hθfin : θ.Finite := by
    refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (P.comap Φ)) ?_
    have hc : θ.comp (Ideal.Quotient.mk (P.comap Φ)) = (Ideal.Quotient.mk P).comp Φ :=
      RingHom.ext fun x => rfl
    rw [hc]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin
  let := θ.toAlgebra
  have : Module.Finite _ _ := hθfin
  have : Algebra.IsIntegral (MvPowerSeries (Fin T.card) (ResidueField S) ⧸ P.comap Φ)
      (S ⧸ P) := Algebra.IsIntegral.of_finite _ _
  have h1 := ringKrullDim_eq_of_isIntegral hθinj
  have h2 := ringKrullDim_quotient_lt (P.comap Φ) hq
    (by rw [hV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  rw [h1, logBasicNb3_dim_quotient hD hequi P hP, hn, hV] at h2
  exact lt_irrefl _ h2

theorem logStratum_isClassDD (hD : IsLogGerm D e p₀ N₀) :
    ∃ _ : Nontrivial (logStratum D e), IsClassDD (logStratum D e) :=
  logBasicNb3_isClassDD_of hD fun _ hQ =>
    logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes_range hD hQ

section LogBasicNRanks

private theorem logBasicN_nzd_of_not_mem {R : Type*} [CommRing R] [IsReduced R] {x : R}
    (hx : ∀ Q ∈ minimalPrimes R, x ∉ Q) : x ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  all_goals
    by_contra hy0
    have hnil : y ∉ sInf (minimalPrimes R) := by
      intro hmem
      have h2 : sInf (minimalPrimes R) = ⊥ := by
        show sInf (Ideal.minimalPrimes (⊥ : Ideal R)) = ⊥
        rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]
      rw [h2, Ideal.mem_bot] at hmem
      exact hy0 hmem
    rw [Ideal.mem_sInf] at hnil
    push Not at hnil
    obtain ⟨Q, hQ, hyQ⟩ := hnil
    have hQp : Q.IsPrime := hQ.1.1
    have h1 : x * y ∈ Q := by
      first
      | (rw [hy]; exact Q.zero_mem)
      | (rw [mul_comm, hy]; exact Q.zero_mem)
    rcases hQp.mem_or_mem h1 with h | h
    · exact hx Q hQ h
    · exact hyQ h

private theorem logBasicN_cohenSigma {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] {σ : Type*} [Fintype σ] (ι : ResidueField A →+* A)
    (hι : ∀ c, residue A (ι c) = c) (hn : ringKrullDim A = (Fintype.card σ : ℕ))
    (y : σ → A) (hy : ∀ z, y z ∈ maximalIdeal A)
    (hprim : (Ideal.span (Set.range y)).radical = maximalIdeal A) :
    ∃ Φ : MvPowerSeries σ (ResidueField A) →+* A, Φ.comp MvPowerSeries.C = ι ∧
      (∀ z, Φ (MvPowerSeries.X z) = y z) ∧ Φ.Finite ∧ Function.Injective Φ := by
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal A) y hy
  let eσ : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let R := (MvPowerSeries.renameEquiv (ResidueField A) eσ).toRingEquiv
  let Φ' : MvPowerSeries (Fin (Fintype.card σ)) (ResidueField A) →+* A := Φ.comp R.toRingHom
  have hΦ'C : Φ'.comp MvPowerSeries.C = ι := by
    ext c
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.C c)) = ι c
    rw [MvPowerSeries.rename_C]
    exact RingHom.congr_fun hΦC c
  have hΦ'X : ∀ i, Φ' (MvPowerSeries.X i) = (y ∘ eσ) i := by
    intro i
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.X i)) = _
    rw [MvPowerSeries.rename_X, hΦX]
    rfl
  have hprim' : (Ideal.span (Set.range (y ∘ eσ))).radical = maximalIdeal A := by
    rw [Set.range_comp, eσ.range_eq_univ, Set.image_univ]
    exact hprim
  obtain ⟨hfin', hinj'⟩ := cohen_finite_injective ι hι hn (y ∘ eσ) (fun i => hy _) hprim' Φ'
    hΦ'C hΦ'X
  have hΦeq : Φ = Φ'.comp R.symm.toRingHom := by
    ext z
    show Φ z = Φ (R (R.symm z))
    rw [RingEquiv.apply_symm_apply]
  refine ⟨Φ, hΦC, hΦX, ?_, ?_⟩
  · rw [hΦeq]
    exact RingHom.Finite.comp hfin' (RingHom.Finite.of_surjective _ R.symm.surjective)
  · rw [hΦeq]
    exact hinj'.comp R.symm.injective

private theorem logBasicN_rad_D {D : Type*} [CommRing D] [IsLocalRing D] {s n : ℕ} (e : Fin s → D)
    (t : Fin n → D) (N : ℕ)
    (hN : ((maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span (Set.range e)).radical)) ^ (N + 1) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk (Ideal.span (Set.range e)).radical (t i)) *
        ((maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span (Set.range e)).radical)) ^ N) :
    maximalIdeal D ≤ (Ideal.span (Set.range t) ⊔ Ideal.span (Set.range e)).radical := by
  set π := Ideal.Quotient.mk (Ideal.span (Set.range e)).radical
  intro x hx
  have h1 : π x ^ (N + 1) ∈ ((maximalIdeal D).map π) ^ (N + 1) :=
    Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hx) _
  rw [hN] at h1
  have h2 := (Ideal.mul_le_inf.trans inf_le_left) h1
  have hspan : Ideal.span (Set.range fun i => π (t i)) = (Ideal.span (Set.range t)).map π := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hspan, ← map_pow] at h2
  obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 h2
  have hdiff : x ^ (N + 1) - z ∈ (Ideal.span (Set.range e)).radical := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hzx, sub_self]
  have h3 : x ^ (N + 1) ∈ (Ideal.span (Set.range t) ⊔ Ideal.span (Set.range e)).radical := by
    have e1 : x ^ (N + 1) = z + (x ^ (N + 1) - z) := by ring
    rw [e1]
    exact add_mem (Ideal.le_radical (Ideal.mem_sup_left hz))
      (Ideal.radical_mono le_sup_right hdiff)
  exact (Ideal.radical_isRadical _) ⟨N + 1, h3⟩

private theorem logBasicN_rad_A {D : Type*} [CommRing D] [IsLocalRing D] {s n : ℕ} (e : Fin s → D)
    (j : Fin s) (t : Fin n → D) [IsLocalRing (D ⧸ Ideal.span {e j})]
    (hm : maximalIdeal D ≤ (Ideal.span (Set.range t) ⊔ Ideal.span (Set.range e)).radical)
    (hy : ∀ z, (Sum.elim (fun i => Ideal.Quotient.mk (Ideal.span {e j}) (t i))
      (fun k : {k : Fin s // k ≠ j} => Ideal.Quotient.mk (Ideal.span {e j}) (e k.1)) z) ∈
        maximalIdeal (D ⧸ Ideal.span {e j})) :
    (Ideal.span (Set.range (Sum.elim (fun i => Ideal.Quotient.mk (Ideal.span {e j}) (t i))
      (fun k : {k : Fin s // k ≠ j} => Ideal.Quotient.mk (Ideal.span {e j}) (e k.1))))).radical =
        maximalIdeal (D ⧸ Ideal.span {e j}) := by
  set mkJ := Ideal.Quotient.mk (Ideal.span {e j})
  set y := Sum.elim (fun i => mkJ (t i)) (fun k : {k : Fin s // k ≠ j} => mkJ (e k.1))
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff (maximalIdeal.isMaximal _).isPrime).2
    (Ideal.span_le.2 (by rintro _ ⟨z, rfl⟩; exact hy z))) ?_
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : x ∈ maximalIdeal D := by
    by_contra hx
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
    exact (mem_maximalIdeal _).1 ha (hx.map _)
  have hmap : (Ideal.span (Set.range t) ⊔ Ideal.span (Set.range e)).map mkJ ≤
      Ideal.span (Set.range y) := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, sup_le_iff]
    constructor
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      by_cases hk : k = j
      · rw [hk]
        have : mkJ (e j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
        rw [this]
        exact (Ideal.span (Set.range y)).zero_mem
      · exact Ideal.subset_span ⟨Sum.inr ⟨k, hk⟩, rfl⟩
  exact Ideal.radical_mono hmap (Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ (hm hx)))

private theorem logBasicN_cancel_one {x : WithBot ℕ∞} {m : ℕ}
    (h : x + 1 = ((m + 1 : ℕ) : WithBot ℕ∞)) : x = (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.bot_add] at h
    exact WithBot.natCast_ne_bot _ h.symm
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) = (((m + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add, WithBot.coe_one]
        exact_mod_cast h
      have h3 := WithBot.coe_injective h2
      simp at h3
      rw [← Nat.cast_one, ← Nat.cast_add] at h3
      exact ENat.top_ne_natCast _ h3
    | coe k =>
      have h1 : ((k + 1 : ℕ) : WithBot ℕ∞) = ((m + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have h2 : k + 1 = m + 1 := by exact_mod_cast h1
      have h3 : k = m := by omega
      subst h3
      rfl

private theorem logBasicN_coeffField (hD : IsLogGerm D e p₀ N₀) (j : Fin s)
    [IsLocalRing (D ⧸ Ideal.span {e j})]
    [IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e j})) (D ⧸ Ideal.span {e j})] :
    ∃ ι : ResidueField (D ⧸ Ideal.span {e j}) →+* D ⧸ Ideal.span {e j},
      ∀ c, residue _ (ι c) = c := by
  have := hD.isNoetherianRing
  set p := ringChar (ResidueField D) with hpdef
  have hp : p.Prime := hD.prime_residueChar
  have : Fact p.Prime := ⟨hp⟩
  have hpA : ((p : ℕ) : D ⧸ Ideal.span {e j}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {e j}))]
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h, map_zero]
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (h j)
  have : CharP (D ⧸ Ideal.span {e j}) p := (CharP.charP_iff_prime_eq_zero hp).2 hpA
  have : CharP (ResidueField (D ⧸ Ideal.span {e j})) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (residue (D ⧸ Ideal.span {e j})), hpA, map_zero])
  exact exists_coefficientField (p := p)

private theorem logBasicN_lift_mem [Nontrivial (logStratum D e)] {n : ℕ}
    {φS : MvPowerSeries (Fin n) (ResidueField (logStratum D e)) →+* logStratum D e}
    (hφS : IsReductionProjection (logStratum D e) φS) (t : Fin n → D)
    (ht : ∀ i, logStratumMk D e (t i) = φS (MvPowerSeries.X i)) : ∀ i, t i ∈ maximalIdeal D := by
  intro i
  have hXm : φS (MvPowerSeries.X i) ∈ maximalIdeal (logStratum D e) := by
    have := hφS.isProjection.isLocalHom
    refine map_nonunit φS _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := hu.map (logStratumMk D e)
  rw [ht i] at h1
  exact (mem_maximalIdeal _).1 hXm h1

private theorem logBasicN_dimD (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] {n : ℕ}
    {φS : MvPowerSeries (Fin n) (ResidueField (logStratum D e)) →+* logStratum D e}
    (hφS : IsReductionProjection (logStratum D e) φS) :
    ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞) := by
  have hdimS : ringKrullDim (logStratum D e) = n := by
    letI := φS.toAlgebra
    have : Algebra.IsIntegral (MvPowerSeries (Fin n) (ResidueField (logStratum D e)))
        (logStratum D e) := ⟨fun x => (hφS.isProjection.finite.to_isIntegral) x⟩
    rw [← ringKrullDim_eq_of_isIntegral hφS.isProjection.injective,
      ringKrullDim_mvPowerSeries, Fintype.card_fin]
  rw [← hD.dim_quotient]
  have h3 : ringKrullDim (D ⧸ Ideal.span (Set.range e)) = ringKrullDim (logStratum D e) := by
    show _ = ringKrullDim (D ⧸ (Ideal.span (Set.range e)).radical)
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  rw [h3, hdimS]
  push_cast
  rfl

private theorem logBasicN_dimA (hD : IsLogGerm D e p₀ N₀) (j : Fin s) {n : ℕ}
    (hdimD : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (D ⧸ Ideal.span {e j}) = ((n + (s - 1) : ℕ) : WithBot ℕ∞) := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  obtain ⟨d0, -, hd0, hdmin⟩ := hD.equidimensional
  have hnzd : e j ∈ nonZeroDivisors D := by
    refine logBasicN_nzd_of_not_mem fun Q hQ hjQ => ?_
    have hQmin : Q ∈ (Ideal.span (e '' (({j} : Finset (Fin s)) : Set (Fin s)))).minimalPrimes := by
      refine ⟨⟨hQ.1.1, ?_⟩, fun P hP hPQ => hQ.2 ⟨hP.1, bot_le⟩ hPQ⟩
      rw [Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
      exact hjQ
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD {j} hQmin
    rw [hdmin Q hQ, hd0, Finset.card_singleton] at h1
    have h2 : ((d0 + 1 : ℕ) : WithBot ℕ∞) = (d0 : WithBot ℕ∞) := by exact_mod_cast h1
    have h3 : d0 + 1 = d0 := by exact_mod_cast h2
    omega
  have hht : ((maximalIdeal D).height : WithBot ℕ∞) = ringKrullDim D := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have hdimA0 := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors hnzd hht
    (hD.mem_maximalIdeal j)
  have hs : 0 < s := j.pos
  rw [hdimD, show n + s = (n + (s - 1)) + 1 by omega] at hdimA0
  exact logBasicN_cancel_one hdimA0

private theorem logBasicN_ranks (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) :
    (logMuRanks D e).Nonempty := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have hDc : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  set j : Fin s := ⟨0, hs⟩ with hjdef
  have hJm : Ideal.span {e j} ≤ maximalIdeal D :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (hD.mem_maximalIdeal j))
  have hJ : Ideal.span {e j} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJm
  have : IsLocalRing (D ⧸ Ideal.span {e j}) := sepFinite_quotient_isLocalRing _ hJ
  have : IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e j})) (D ⧸ Ideal.span {e j}) :=
    sepFinite_quotient_isAdicComplete _ hJ
  obtain ⟨ι, hι⟩ := logBasicN_coeffField hD j
  obtain ⟨hSnt, hSDD⟩ := logStratum_isClassDD hD
  obtain ⟨n, φS, hφS, -⟩ := ClassDD.exists_isReductionProjection hSDD
  have hπS : Function.Surjective (logStratumMk D e) := Ideal.Quotient.mk_surjective
  choose t ht using fun i => hπS (φS (MvPowerSeries.X i))
  have hmS : (maximalIdeal D).map (logStratumMk D e) = maximalIdeal (logStratum D e) :=
    map_maximalIdeal_of_surjective _ hπS
  have htm : ∀ i, t i ∈ maximalIdeal D := logBasicN_lift_mem hφS t ht
  have hdimD := logBasicN_dimD hD hφS
  have hdimA := logBasicN_dimA hD j hdimD
  have hmA : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j})) =
      maximalIdeal (D ⧸ Ideal.span {e j}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmkm : ∀ x ∈ maximalIdeal D, Ideal.Quotient.mk (Ideal.span {e j}) x ∈
      maximalIdeal (D ⧸ Ideal.span {e j}) := fun x hx => hmA ▸ Ideal.mem_map_of_mem _ hx
  have hy : ∀ z, (Sum.elim (fun i => Ideal.Quotient.mk (Ideal.span {e j}) (t i))
      (fun k : {k : Fin s // k ≠ j} => Ideal.Quotient.mk (Ideal.span {e j}) (e k.1)) z) ∈
        maximalIdeal (D ⧸ Ideal.span {e j}) := by
    rintro (i | k)
    · exact hmkm _ (htm i)
    · exact hmkm _ (hD.mem_maximalIdeal k.1)
  obtain ⟨N, hN⟩ := hφS.exists_reduction
  have hproj : Ideal.span (Set.range fun i => logStratumMk D e (t i)) =
      projectionIdeal (logStratum D e) φS := by
    rw [projectionIdeal]
    congr 1
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (ht i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, ht i⟩
  have hred : ((maximalIdeal D).map (logStratumMk D e)) ^ (N + 1) =
      Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
        ((maximalIdeal D).map (logStratumMk D e)) ^ N := by
    rw [hproj, hmS]
    exact hN
  have hprim := logBasicN_rad_A e j t (logBasicN_rad_D e t N hred) hy
  have hcard : Fintype.card (Fin n ⊕ {k : Fin s // k ≠ j}) = n + (s - 1) := by
    simp [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin]
  obtain ⟨Φ, hΦC, hΦX, hfin, hinj⟩ := logBasicN_cohenSigma ι hι (by rw [hdimA, hcard]) _ hy hprim
  refine ⟨_, j, ResidueField (D ⧸ Ideal.span {e j}), inferInstance, n, Φ, hdimD, hinj, hfin,
    fun y' => ?_, fun i => ?_, fun k => ?_, ⟨t, fun i => (hΦX (Sum.inl i)).symm, N, hred⟩, rfl⟩
  · have hC : ∀ c, Φ (MvPowerSeries.C c) = ι c := fun c => RingHom.congr_fun hΦC c
    refine ⟨residue _ y', ?_, fun c hc => ?_⟩
    · beta_reduce
      rw [hmA, hC, ← residue_eq_zero_iff, map_sub, hι, sub_self]
    · beta_reduce at hc
      rw [hmA, hC, ← residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
      exact hc.symm
  · rw [hΦX]
    exact Ideal.mem_map_of_mem _ (htm i)
  · rw [hΦX]
    rfl

end LogBasicNRanks

theorem logMuRanks_nonempty (hD : IsLogGerm D e p₀ N₀) (hs : 0 < s) :
    (logMuRanks D e).Nonempty :=
  logBasicN_ranks hD hs

theorem logStratum_mu_le (hD : IsLogGerm D e p₀ N₀) [Nontrivial (logStratum D e)] :
    ClassDD.mu (logStratum D e) ≤ logMu D e := by
  by_cases hs : s = 0
  · rw [logMu, if_pos hs]
    have : IsReduced D := hD.isReduced
    have hrad : (Ideal.span (Set.range e)).radical = ⊥ := by
      subst hs
      rw [Set.range_eq_empty e, Ideal.span_empty]
      exact nilradical_eq_zero D
    exact le_of_eq (ClassDDTransport.mu_eq
      ((RingEquiv.quotientBot D).symm.trans (Ideal.quotEquivOfEq hrad.symm)))
  · have hs' : 0 < s := Nat.pos_of_ne_zero hs
    obtain ⟨r, hr⟩ := logMuRanks_nonempty hD hs'
    rw [← logMu_eq_of_mem hD hs' hr]
    obtain ⟨Δ, rfl⟩ := logBasicMu_exists_data hr
    exact logBasicMu_stratum_mu_le hD Δ

private theorem logBasicNb3_le_of_mem_weighted {R : Type*} [CommRing R] {a : ℕ} (Y : Fin a → R)
    (w : Fin a → ℝ) (v : RealValuation R) (h0 : ∀ h : R, 0 ≤ v h) {r : ℝ} (hr : 0 ≤ r)
    (hY : ∀ j, ((w j * r : ℝ) : WithTop ℝ) ≤ v (Y j)) {l : ℝ} {c : R}
    (hc : c ∈ weightedMonomialIdeal Y w l) : ((l * r : ℝ) : WithTop ℝ) ≤ v c := by
  classical
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    have key : ∀ S : Finset (Fin a),
        (((∑ j ∈ S, (b j : ℝ) * w j) * r : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ S, Y j ^ b j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [v.map_one]
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
          WithTop.coe_add]
        refine add_le_add ?_ ih
        have h1 : ((((b j : ℝ) * w j) * r : ℝ) : WithTop ℝ) = b j • ((w j * r : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]
          congr 1
          ring
        rw [h1]
        exact nsmul_le_nsmul_right (hY j) _
    refine le_trans ?_ (key Finset.univ)
    exact WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hb hr)
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (le_min hx hy) (v.map_add x y)
  | smul c x _ hx =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hx

private theorem logBasicNb3_mem_level {R : Type*} [CommRing R] {a : ℕ} (Y : Fin a → R)
    (w : Fin a → ℝ) (z : R) {μ : ℕ} {c : ℕ → R}
    (hc : ∀ l, 1 ≤ l → l ≤ μ → c l ∈ weightedMonomialIdeal Y w l)
    (heq : z ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * z ^ (μ - l) = 0) :
    z ∈ valuativeLevel Y w 1 := by
  intro v _ h0 r hr hY
  by_contra hlt
  push Not at hlt
  have hgt : v z ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hgt
  rw [← ht] at hlt
  have htr : t < r := by
    have : ((t : ℝ) : WithTop ℝ) < ((1 * r : ℝ) : WithTop ℝ) := hlt
    rw [one_mul] at this
    exact_mod_cast this
  have hsum : ((μ * t : ℝ) : WithTop ℝ) < v (∑ l ∈ Finset.Icc 1 μ, c l * z ^ (μ - l)) := by
    refine v.map_lt_sum WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.1 hl
    have hcl := logBasicNb3_le_of_mem_weighted Y w v h0 hr hY (hc l hl1 hlm)
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add hcl le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlm' : (l : ℝ) ≤ μ := by exact_mod_cast hlm
    push_cast [Nat.cast_sub hlm]
    nlinarith
  have hgm : v (z ^ μ) = ((μ * t : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have e : z ^ μ = -∑ l ∈ Finset.Icc 1 μ, c l * z ^ (μ - l) := eq_neg_of_add_eq_zero_left heq
  rw [e, v.map_neg] at hgm
  rw [hgm] at hsum
  exact lt_irrefl _ hsum

section ClassDDLift

variable {S : Type u} [CommRing S] [IsLocalRing S] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField S) p] {N : ℕ} [NeZero N]

private theorem logBasicNb3_classDD_lift (hS : IsClassDD S) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim S < N) :
    ∃ (m a f : ℕ) (x : Fin m → S) (Y : Fin a → S) (u : Fin f → S) (w : Fin a → ℚ),
      Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal S ∧
      ringKrullDim S = ((a + f : ℕ) : WithBot ℕ∞) ∧
      (∀ j, 0 < w j ∧ w j ≤ 1) ∧
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = ClassDD.inv S g ∧
      ∀ i, ∃ (μ : ℕ) (c : ℕ → S),
        (∀ l, 1 ≤ l → l ≤ μ → c l ∈ weightedMonomialIdeal Y (fun j => (w j : ℝ)) l) ∧
        x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0 := by
  classical
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hS g hg hdim
  have := hS.isNoetherianRing
  set z : Fin m → S := fun i => x i - φ (c i) with hz
  have hcard : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hS hφ.isProjection hdim).le
  choose wq hwq using MonicSystem.IsOptimal.weights_rational f g hcard hJ
  have hzm : ∀ i, z i ∈ maximalIdeal S := by
    intro i
    have h1 : z i ∈ ClassDD.dIdeal S g 1 := by
      rw [ClassDD.dIdeal_eq hS g hg hdim hφ hx hf hJ one_pos le_rfl]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    exact le_maximalIdeal (ClassDD.dIdeal_isPrimary hS g hg hdim one_pos le_rfl).1.ne_top h1
  have hYm : ∀ s, φ (C.Y s) ∈ maximalIdeal S := fun s =>
    liftClassDD_map_mem_maximalIdeal hφ.isProjection (C.isParameters.mem_maximalIdeal s)
  have hmax : maximalIdeal S ≤ Ideal.span (Set.range z ∪ Set.range fun s => φ (C.Y s)) := by
    intro d hdm
    obtain ⟨h, hh⟩ := LocalInvariant.rootIdeal_exists_sub_mem hx c d
    have hzle : Ideal.span (Set.range z) ≤ maximalIdeal S :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzm i)
    have hφh : φ h ∈ maximalIdeal S := by
      have : φ h = d - (d - φ h) := by ring
      rw [this]
      exact Ideal.sub_mem _ hdm (hzle hh)
    have hhm : h ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField S)) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hφh ⊢
      exact fun hu => hφh (hu.map φ)
    have h2 := Ideal.mem_map_of_mem φ (liftClassDD_maximalIdeal_le_span C hhm)
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have : d = (d - φ h) + φ h := by ring
    rw [this, Ideal.span_union]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hh) (Ideal.mem_sup_right h2)
  obtain ⟨eP⟩ : Nonempty (Fin (Fintype.card {s // 0 < C.w s}) ≃ {s // 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨eU⟩ : Nonempty (Fin (Fintype.card {s // ¬ 0 < C.w s}) ≃ {s // ¬ 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  set Y : Fin (Fintype.card {s // 0 < C.w s}) → S := fun j => φ (C.Y (eP j)) with hY
  set u : Fin (Fintype.card {s // ¬ 0 < C.w s}) → S := fun j => φ (C.Y (eU j)) with hu
  set w : Fin (Fintype.card {s // 0 < C.w s}) → ℚ := fun j => wq (eP j) with hw
  have hwj : ∀ j, (w j : ℝ) = C.w (eP j) := fun j => (hwq _).symm
  have hwC : (fun j => (w j : ℝ)) = fun j => C.w (eP j) := funext hwj
  have hI : ∀ a : ℝ, (C.ideal a).map φ = weightedMonomialIdeal Y (fun j => (w j : ℝ)) a := by
    intro a
    rw [hwC]
    exact liftClassDD_map_ideal C φ eP a
  have hYU : Set.range Y ∪ Set.range u = Set.range fun s => φ (C.Y s) := by
    ext d
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      by_cases hs : 0 < C.w s
      · exact Or.inl ⟨eP.symm ⟨s, hs⟩, by simp [Y]⟩
      · exact Or.inr ⟨eU.symm ⟨s, hs⟩, by simp [u]⟩
  have hef : Fintype.card {s // 0 < C.w s} + Fintype.card {s // ¬ 0 < C.w s} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_fin]
  refine ⟨m, _, _, z, Y, u, w, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.union_assoc, hYU]
      rintro _ (⟨i, rfl⟩ | ⟨s, rfl⟩)
      exacts [hzm i, hYm s]
    · rw [Set.union_assoc, hYU]
      exact hmax
  · rw [hef]
    exact liftClassDD_ringKrullDim hS hφ.isProjection
  · intro j
    have h2 : (0 : ℝ) < (w j : ℝ) := by rw [hwj]; exact (eP j).2
    have h3 : (w j : ℝ) ≤ 1 := by rw [hwj]; exact hJ.1.1 _
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  · have hinv : ENNReal.ofReal (g.psi C.w) = ClassDD.inv S g := by
      rw [hJ.2, ClassDD.inv_eq_inv hS g hg hdim hφ hx hf]
    rw [← hinv]
    congr 1
    let E : Fin n ≃ Fin (Fintype.card {s // 0 < C.w s}) ⊕ Fin (Fintype.card {s // ¬ 0 < C.w s}) :=
      (Equiv.sumCompl (fun s => 0 < C.w s)).symm.trans (Equiv.sumCongr eP.symm eU.symm)
    have hCw : C.w = Sum.elim (fun j => (w j : ℝ)) (0 : Fin (Fintype.card {s // ¬ 0 < C.w s}) → ℝ)
        ∘ E := by
      funext s
      simp only [E, Function.comp_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
      rcases h : (Equiv.sumCompl (fun s => 0 < C.w s)).symm s with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · have hss : s = s' := by simpa using (Equiv.symm_apply_eq _).1 h
        subst hss
        simp [hwj]
      · have hss : s = s' := by simpa using (Equiv.symm_apply_eq _).1 h
        subst hss
        simp only [Sum.map_inr, Sum.elim_inr, Pi.zero_apply]
        exact le_antisymm (not_lt.1 hs') (C.nonneg s)
    have hpsi := congrArg g.psi hCw
    rw [Gauge.psi_comp_equiv, Gauge.psi_sum_elim_zero] at hpsi
    · exact hpsi.symm
    · intro j
      rw [hwj]
      exact (eP j).2.le
    · simp only [Fintype.card_fin]
      rw [Fintype.card_fin] at hcard
      omega
  · intro i
    refine ⟨f.deg, fun l => φ ((Polynomial.taylor (c i) (f.f i)).coeff (f.deg - l)), ?_, ?_⟩
    · intro l hl1 hl
      rw [← hI]
      exact Ideal.mem_map_of_mem φ (hJ.1.2 _ l hl1 hl)
    · have hmon : (Polynomial.taylor (c i) (f.f i)).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]
        exact f.monic _
      have hdeg : (Polynomial.taylor (c i) (f.f i)).natDegree = f.deg := by
        rw [Polynomial.natDegree_taylor, f.natDegree_eq]
      have h0 : (Polynomial.taylor (c i) (f.f i)).eval₂ φ (z i) = 0 := by
        rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_C, hz, sub_add_cancel]
        exact LocalInvariant.improvement_eval₂_eq_zero hS hφ.isProjection (hf.map_eq _)
      have h5 := liftClassDD_monic_eq φ _ hmon _ h0
      rw [hdeg] at h5
      exact h5

end ClassDDLift

theorem logGerm_exists_lift [NeZero N₀] (g : Gauge N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hD : IsLogGerm D e p₀ N₀) :
    logInv1 D e g ≠ ⊤ ∧ ∃ (m a f : ℕ) (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D)
      (w : Fin a → ℚ), IsLogGermLift (e := e) g x Y u w := by
  classical
  obtain ⟨hnt, hS⟩ := logBasicNb3_isClassDD_of hD fun _ hQ =>
    logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes_range hD hQ
  have := hnt
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  have : CharP (ResidueField (logStratum D e)) (ringChar (ResidueField D)) :=
    logBasicNb3_charP_residue hD
  have := hD.isNoetherianRing
  have hdim : ringKrullDim (logStratum D e) < N₀ := by
    obtain ⟨n, hn, hdD, -⟩ := hD.equidimensional
    refine lt_of_le_of_lt (ringKrullDim_quotient_le _) ?_
    rw [hdD]
    exact_mod_cast (by omega : n < N₀)
  have hinv : logInv1 D e g = ClassDD.inv (logStratum D e) g := by
    unfold logInv1
    rw [dif_pos hnt]
  refine ⟨by rw [hinv]; exact ClassDD.inv_ne_top hS g hg hdim, ?_⟩
  obtain ⟨m, a, f, xb, Yb, ub, w, hspan, hdimS, hw, hpsi, heq⟩ :=
    logBasicNb3_classDD_lift hS g hg hdim
  have hsurj : Function.Surjective (logStratumMk D e) := Ideal.Quotient.mk_surjective
  set x0 : Fin m → D := fun i => Function.surjInv hsurj (xb i) with hx0def
  set Y : Fin a → D := fun j => Function.surjInv hsurj (Yb j) with hYdef
  set u : Fin f → D := fun j => Function.surjInv hsurj (ub j) with hudef
  have hx0 : ∀ i, logStratumMk D e (x0 i) = xb i := fun i => Function.surjInv_eq hsurj _
  have hY : ∀ j, logStratumMk D e (Y j) = Yb j := fun j => Function.surjInv_eq hsurj _
  have hu : ∀ j, logStratumMk D e (u j) = ub j := fun j => Function.surjInv_eq hsurj _
  obtain ⟨k, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Ideal.span (Set.range e)).radical)
  have htr : ∀ j, t j ∈ (Ideal.span (Set.range e)).radical := fun j => by
    rw [← ht]
    exact Submodule.subset_span ⟨j, rfl⟩
  set x : Fin (m + k) → D := Fin.append x0 t with hxdef
  have hpull : ∀ d : D, logStratumMk D e d ∈ maximalIdeal (logStratum D e) →
      d ∈ maximalIdeal D := fun d hd => by
    rw [mem_maximalIdeal, mem_nonunits_iff] at hd ⊢
    exact fun hu => hd (hu.map _)
  have hmS : ∀ y ∈ Set.range xb ∪ Set.range Yb ∪ Set.range ub,
      y ∈ maximalIdeal (logStratum D e) := fun y hy => hspan ▸ Ideal.subset_span hy
  refine ⟨_, a, f, x, Y, u, w, ?_, ?_, hw, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro d (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · induction i using Fin.addCases with
        | left i =>
          rw [hxdef, Fin.append_left]
          exact hpull _ (by rw [hx0]; exact hmS _ (Or.inl (Or.inl ⟨i, rfl⟩)))
        | right i =>
          rw [hxdef, Fin.append_right]
          exact logBasicNb3_radical_le hD (htr i)
      · exact hpull _ (by rw [hY]; exact hmS _ (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact hpull _ (by rw [hu]; exact hmS _ (Or.inr ⟨j, rfl⟩))
      · exact hD.mem_maximalIdeal j
    · intro d hd
      set M := Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) with hM
      have hJ : maximalIdeal (logStratum D e) ≤ M.map (logStratumMk D e) := by
        rw [← hspan, Ideal.span_le]
        rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        · rw [← hx0]
          refine Ideal.mem_map_of_mem _ (Ideal.subset_span ?_)
          exact Or.inl (Or.inl (Or.inl ⟨Fin.castAdd k i, by rw [hxdef, Fin.append_left]⟩))
        · rw [← hY]
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
        · rw [← hu]
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
      have hdS : logStratumMk D e d ∈ maximalIdeal (logStratum D e) := by
        rw [← map_maximalIdeal_of_surjective (logStratumMk D e) hsurj]
        exact Ideal.mem_map_of_mem _ hd
      obtain ⟨y, hyM, hyd⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 (hJ hdS)
      have hrad : d - y ∈ (Ideal.span (Set.range e)).radical :=
        Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub]; exact sub_eq_zero.2 hyd.symm)
      have hradM : (Ideal.span (Set.range e)).radical ≤ M := by
        rw [← ht, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span
          (Or.inl (Or.inl (Or.inl ⟨Fin.natAdd m j, by rw [hxdef, Fin.append_right]⟩)))
      have hdy : d = y + (d - y) := by ring
      rw [hdy]
      exact M.add_mem hyM (hradM hrad)
  · rw [← logBasicNb3_dim hD, hdimS, ← Nat.cast_add]
  · rw [hinv]
    exact hpsi
  · intro i
    induction i using Fin.addCases with
    | left i =>
      have hYb : (fun j => logStratumMk D e (Y j)) = Yb := funext hY
      rw [hxdef, Fin.append_left, hx0, hYb]
      obtain ⟨μ, c, hc, he⟩ := heq i
      exact logBasicNb3_mem_level Yb _ (xb i) hc he
    | right i =>
      rw [hxdef, Fin.append_right, Ideal.Quotient.eq_zero_iff_mem.2 (htr i)]
      exact Ideal.zero_mem _

variable {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem logOmega_const_mem (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w) :
    ∃ M : ℝ, ∀ M' : ℝ, M ≤ M' → (fun _ => M') ∈ logOmega (e := e) x Y w := by
  have := hD.isNoetherianRing
  have hSred : IsReduced (logStratum D e) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  set π := logStratumMk D e with hπ
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
    exact_mod_cast this
  have hw0 : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast (hL.2.2.1 j).1
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j =>
    logBasicN_nat_of_rat (w j) (hL.2.2.1 j).1.le (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose nn hnn using hnn
  have hEq : ∀ i, ∃ (mi Ki : ℕ) (c : ℕ → D), 1 ≤ mi ∧ 1 ≤ Ki ∧
      (∀ l, c l ∈ valuativeMonomialIdeal Y nn (l * N)) ∧
      (x i ^ mi + ∑ l ∈ Finset.Icc 1 mi, c l * x i ^ (mi - l)) ^ Ki ∈
        Ideal.span (Set.range e) := by
    intro i
    have h1 := hL.2.2.2.2 i
    have h2 : π (x i) ∈ valuativeLevel (fun j => π (Y j)) (fun j => (nn j : ℝ)) (N : ℝ) := by
      have e1 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
        funext j
        rw [hnn j, Pi.smul_apply, smul_eq_mul]
      rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
      exact h1
    obtain ⟨mi, cb, hm, hcb, heq⟩ := (valuativeLevel_iff_equation _ nn N _).1 h2
    have hlift : ∀ l, ∃ c' ∈ valuativeMonomialIdeal Y nn (l * N), π c' = cb l := by
      intro l
      have := hcb l
      rw [logBasicN_II_map π Y nn] at this
      exact (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 this
    choose c hc hcc using hlift
    have hE : x i ^ mi + ∑ l ∈ Finset.Icc 1 mi, c l * x i ^ (mi - l) ∈
        (Ideal.span (Set.range e)).radical := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      show π _ = 0
      rw [map_add, map_pow, map_sum]
      simp only [map_mul, map_pow, hcc]
      exact heq
    obtain ⟨K0, hK0⟩ := hE
    exact ⟨mi, K0 + 1, c, hm, by omega, hc, by
      rw [pow_succ]
      exact Ideal.mul_mem_right _ _ hK0⟩
  choose mi Ki c hm hK hc hmem using hEq
  refine ⟨∑ i, ((Ki i * mi i : ℕ) : ℝ), fun M' hM' => ?_⟩
  have hM0 : 0 ≤ M' := le_trans (Finset.sum_nonneg fun i _ => by positivity) hM'
  refine ⟨fun _ => hM0, fun i => ?_⟩
  intro v hv h0 ρ hρ hz
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have hlt' : t < ρ := by
    have : t < 1 * ρ := by exact_mod_cast hlt
    linarith
  have ht0 : 0 ≤ t := by
    have := h0 (x i)
    rw [← ht] at this
    exact_mod_cast this
  have hY : ∀ j, (((nn j : ℝ) * (ρ / N) : ℝ) : WithTop ℝ) ≤ v (Y j) := by
    intro j
    have := hz (Fin.castAdd s j)
    simp only [Fin.append_left] at this
    refine le_trans (le_of_eq ?_) this
    rw [hnn j]
    congr 1
    field_simp
  have he : ∀ j, ((M' * ρ : ℝ) : WithTop ℝ) ≤ v (e j) := by
    intro j
    have := hz (Fin.natAdd a j)
    simpa only [Fin.append_right] using this
  set E := x i ^ mi i + ∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l) with hEdef
  have hsum : (((mi i : ℝ) * t : ℝ) : WithTop ℝ) <
      v (∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l)) := by
    refine v.map_lt_sum WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.1 hl
    have hcl := logBasicN_II_val Y nn v h0 (div_nonneg hρ hNpos.le) hY (hc i l)
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add hcl le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have e2 : ((l * N : ℕ) : ℝ) * (ρ / N) = l * ρ := by
      push_cast
      field_simp
    rw [e2]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlm' : (l : ℝ) ≤ mi i := by exact_mod_cast hlm
    push_cast [Nat.cast_sub hlm]
    nlinarith
  have hvE : v E ≤ (((mi i : ℝ) * t : ℝ) : WithTop ℝ) := by
    by_contra hgt
    push Not at hgt
    have hx : x i ^ mi i = E - ∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l) := by
      rw [hEdef]
      ring
    have h3 := v.map_sub E (∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l))
    rw [← hx, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul] at h3
    exact absurd h3 (not_le.2 (lt_min hgt hsum))
  have hlow := logBasicN_span_val e v h0 he (hmem i)
  rw [v.map_pow] at hlow
  have hup : Ki i • v E ≤ (((Ki i : ℝ) * (mi i * t) : ℝ) : WithTop ℝ) := by
    rw [← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right hvE _
  have h4 := le_trans hlow hup
  rw [WithTop.coe_le_coe] at h4
  have hKm : ((Ki i * mi i : ℕ) : ℝ) ≤ M' := le_trans
    (Finset.single_le_sum (f := fun i => ((Ki i * mi i : ℕ) : ℝ)) (fun i _ => by positivity)
      (Finset.mem_univ i)) hM'
  have hKm1 : (1 : ℝ) ≤ ((Ki i * mi i : ℕ) : ℝ) := by
    have : 1 ≤ Ki i * mi i := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hK i; omega)
      (by have := hm i; omega))
    exact_mod_cast this
  push_cast at hKm hKm1
  nlinarith

theorem logOmega_add_nonneg {ε δ : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w)
    (hδ : ∀ j, 0 ≤ δ j) : ε + δ ∈ logOmega (e := e) x Y w := by
  refine ⟨fun j => add_nonneg (hε.1 j) (hδ j), fun i => ?_⟩
  refine logBasicN_level_mono _ (fun k => ?_) 1 (hε.2 i)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, le_refl]
  · simp only [Fin.append_right, Pi.add_apply]
    linarith [hδ j]

theorem logOmega_isClosed (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w) :
    IsClosed (logOmega (e := e) x Y w) := by
  have := hD.isNoetherianRing
  have := hD.isReduced
  have hzall : ∀ k, Fin.append Y e k ∈ maximalIdeal D := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD.mem_maximalIdeal j
  have hw : ∀ j, 0 < (w j : ℝ) := fun j => by exact_mod_cast (hL.2.2.1 j).1
  apply IsSeqClosed.isClosed
  intro εs ε hεs hlim
  have hcoord : ∀ j, Filter.Tendsto (fun n => εs n j) Filter.atTop (nhds (ε j)) := fun j =>
    ((continuous_apply j).tendsto ε).comp hlim
  have hε0 : ∀ j, 0 ≤ ε j := fun j => ge_of_tendsto' (hcoord j) fun n => (hεs n).1 j
  have hωnn : ∀ k, 0 ≤ Fin.append (fun j => (w j : ℝ)) ε k := fun k =>
    Fin.addCases (fun j => by rw [Fin.append_left]; exact (hw j).le)
      (fun j => by rw [Fin.append_right]; exact hε0 j) k
  refine ⟨hε0, fun i => ?_⟩
  rw [logBasicN_centred _ hzall _ hωnn 1 (x i)]
  intro v hv h0 hpos ρ hρ hzv
  refine logBasicN_le_of_forall_lt (h0 _) hρ fun ρ' hρ'0 hρ' => ?_
  have hev : ∀ j, ∀ᶠ n in Filter.atTop, ((εs n j * ρ' : ℝ) : WithTop ℝ) ≤ v (e j) := by
    intro j
    by_cases hve : v (e j) = ⊤
    · exact Filter.Eventually.of_forall fun n => by rw [hve]; exact le_top
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hve
    have hc0 : 0 < c := by
      have := hpos (e j) (hD.mem_maximalIdeal j)
      rw [← hc] at this
      exact_mod_cast this
    have hc1 : ε j * ρ ≤ c := by
      have := hzv (Fin.natAdd a j)
      simp only [Fin.append_right] at this
      rw [← hc] at this
      exact_mod_cast this
    rcases hρ'0.lt_or_eq with hρp | hρp
    · have hlt : ε j < c / ρ' := by
        rw [lt_div_iff₀ hρp]
        rcases (hε0 j).lt_or_eq with h1 | h1
        · nlinarith [mul_lt_mul_of_pos_left hρ' h1]
        · rw [← h1, zero_mul]
          exact hc0
      filter_upwards [(hcoord j).eventually (gt_mem_nhds hlt)] with n hn
      rw [← hc, WithTop.coe_le_coe]
      rw [lt_div_iff₀ hρp] at hn
      exact hn.le
    · exact Filter.Eventually.of_forall fun n => by
        rw [← hρp, mul_zero, ← hc]
        exact_mod_cast hc0.le
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 hev).exists
  have hk : ∀ k, ((Fin.append (fun j => (w j : ℝ)) (εs n) k * ρ' : ℝ) : WithTop ℝ) ≤
      v (Fin.append Y e k) := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · have := hzv (Fin.castAdd s j)
      simp only [Fin.append_left] at this ⊢
      refine le_trans (WithTop.coe_le_coe.2 ?_) this
      exact mul_le_mul_of_nonneg_left hρ'.le (hw j).le
    · simp only [Fin.append_right]
      exact hn j
  exact (hεs n).2 i v hv h0 ρ' hρ'0 hk

theorem logLevel_eq_iInf {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (hz : ∀ i, z i ∈ maximalIdeal R)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (r : ℝ) :
    valuativeLevel z ω r = ⨅ (ω' : Fin n → ℝ) (_ : ∀ i, ω i < ω' i), valuativeLevel z ω' r :=
  logBasicN_iInf z hz ω hω r

end Germ

end LargeCharacteristic.Mixed

end
