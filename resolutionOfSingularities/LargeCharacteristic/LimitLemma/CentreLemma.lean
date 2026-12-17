import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.GoodWeierstrass
import LargeCharacteristic.LimitLemma.TauLemma
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.LimitLemma.InitialFactorFacts

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

def rootsBelow {F : Type*} [Field F] (nuHat : RealValuation F) {r : ℕ} (th : Fin r → F) (u : F)
    (t : ℝ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun a => nuHat (th a - u) < (t : WithTop ℝ)

namespace ProjectedData

theorem centreLemma_coe_le_toWithTop {a : ℝ} (x : ℝ≥0∞) :
    (a : WithTop ℝ) ≤ centreValuation_toWithTop x ↔ ENNReal.ofReal a ≤ x := by
  induction x using ENNReal.recTopCoe with
  | top => simp [centreValuation_toWithTop_top]
  | coe x =>
    rw [centreValuation_toWithTop_coe, WithTop.coe_le_coe, ENNReal.ofReal, ENNReal.coe_le_coe,
      Real.toNNReal_le_iff_le_coe]

theorem centreLemma_toWithTop_nonneg (x : ℝ≥0∞) : 0 ≤ centreValuation_toWithTop x := by
  rw [← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone (by simp)

theorem centreLemma_weight_nonneg {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    (b : σ →₀ ℕ) : 0 ≤ exponentWeight C.w b :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)

theorem centreLemma_le_iff {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s) (a : ℝ)
    (g : MvPowerSeries σ k) :
    (a : WithTop ℝ) ≤ centreValuation C g ↔
      ∀ b, coeff b (φ g) ≠ 0 → a ≤ exponentWeight C.w b := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨fun _ b _ => ha.trans (centreLemma_weight_nonneg C b), fun _ => ?_⟩
    exact le_trans (by exact_mod_cast ha) (centreLemma_toWithTop_nonneg _)
  · rw [centreValuation_apply, centreLemma_coe_le_toWithTop, C.value_eq_iInf hφ]
    simp only [le_iInf_iff]
    refine forall_congr' fun b => forall_congr' fun _ => ?_
    exact ENNReal.ofReal_le_ofReal_iff (centreLemma_weight_nonneg C b)

theorem centreLemma_exists_eq_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {g : MvPowerSeries σ k} (hg : g ≠ 0) :
    ∃ b, coeff b (φ g) ≠ 0 ∧ centreValuation C g = ((exponentWeight C.w b : ℝ) : WithTop ℝ) := by
  classical
  have hφg : φ g ≠ 0 := fun h => hg (φ.injective (by rw [h, map_zero]))
  obtain ⟨b0, hb0⟩ : ∃ b, coeff b (φ g) ≠ 0 := by
    by_contra h
    push Not at h
    exact hφg (MvPowerSeries.ext fun b => by simp [h b])
  have hfin : (Set.range (exponentWeight C.w) ∩ Set.Iic (exponentWeight C.w b0)).Finite :=
    Centre.finite_exponentWeight_le C.w C.nonneg _
  set T : Set ℝ := {x | ∃ b, coeff b (φ g) ≠ 0 ∧ exponentWeight C.w b = x ∧
    x ≤ exponentWeight C.w b0} with hTdef
  have hT : T.Finite := hfin.subset (by
    rintro _ ⟨b, _, rfl, hle⟩
    exact ⟨⟨b, rfl⟩, hle⟩)
  have hTne : T.Nonempty := ⟨_, b0, hb0, rfl, le_rfl⟩
  obtain ⟨b1, hb1, hwb1, -⟩ := hT.mem_toFinset.1 (Finset.min'_mem _ (hT.toFinset_nonempty.2 hTne))
  have hle : ∀ b, coeff b (φ g) ≠ 0 →
      hT.toFinset.min' (hT.toFinset_nonempty.2 hTne) ≤ exponentWeight C.w b := by
    intro b hb
    rcases le_total (exponentWeight C.w b) (exponentWeight C.w b0) with h | h
    · exact Finset.min'_le _ _ (hT.mem_toFinset.2 ⟨b, hb, rfl, h⟩)
    · exact (Finset.min'_le _ _ (hT.mem_toFinset.2 ⟨b0, hb0, rfl, le_rfl⟩)).trans h
  refine ⟨b1, hb1, le_antisymm ?_ ?_⟩
  · rw [centreValuation_apply, C.value_eq_iInf hφ]
    refine (centreValuation_toWithTop_monotone (iInf₂_le b1 hb1)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal, centreValuation_toWithTop_coe,
      Real.coe_toNNReal _ (centreLemma_weight_nonneg C b1)]
  · rw [hwb1]
    exact (centreLemma_le_iff C hφ _ g).2 hle

theorem centreLemma_min_sub_eq {F : Type*} [Field F] (v : RealValuation F) (x y : F)
    (t : WithTop ℝ) (hy : t < v y) : min (v (x - y)) t = min (v x) t := by
  have e : ∀ a : WithTop ℝ, min (min a (v y)) t = min a t := fun a => by
    rw [min_assoc, min_eq_right hy.le]
  apply le_antisymm
  · have h1 := v.map_add (x - y) y
    rw [sub_add_cancel] at h1
    rw [← e (v (x - y))]
    exact min_le_min h1 le_rfl
  · rw [← e (v x)]
    exact min_le_min (v.map_sub x y) le_rfl

theorem centreLemma_min_le_add {x : WithTop ℝ} {t1 ts : ℝ} (h : t1 ≤ ts) :
    min x (ts : WithTop ℝ) ≤ min x (t1 : WithTop ℝ) + ((ts - t1 : ℝ) : WithTop ℝ) := by
  induction x with
  | top =>
    rw [min_eq_right le_top, min_eq_right le_top, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  | coe x =>
    rw [← WithTop.coe_min, ← WithTop.coe_min, ← WithTop.coe_add, WithTop.coe_le_coe]
    rcases le_total x t1 with hx | hx
    · rw [min_eq_left hx]
      linarith [min_le_left x ts]
    · rw [min_eq_right hx]
      linarith [min_le_right x ts]

theorem centreLemma_coe_untop' {x : WithTop ℝ} (hx : x ≠ ⊤) : ((WithTop.untopD 0 x : ℝ) : WithTop ℝ) = x := by
  induction x with
  | top => exact absurd rfl hx
  | coe x => rfl

theorem centreLemma_le_weight {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    {g : MvPowerSeries σ k} {b : σ →₀ ℕ} (hb : coeff b (φ g) ≠ 0) :
    centreValuation C g ≤ ((exponentWeight C.w b : ℝ) : WithTop ℝ) := by
  rw [centreValuation_apply, C.value_eq_iInf hφ]
  refine (centreValuation_toWithTop_monotone (iInf₂_le b hb)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal, centreValuation_toWithTop_coe,
    Real.coe_toNNReal _ (centreLemma_weight_nonneg C b)]

theorem centreLemma_map_prod {F ι : Type*} [Field F] (v : RealValuation F) (s : Finset ι)
    (f : ι → F) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

theorem centreLemma_neg_one_pow {F : Type*} [Field F] (v : RealValuation F) (m : ℕ) :
    v ((-1 : F) ^ m) = 0 := by
  rw [v.map_pow, v.map_neg, v.map_one, smul_zero]

theorem centreLemma_pow_sub {F : Type*} [Field F] (v : RealValuation F) (x y : F) (a : ℝ)
    (hy : v y = (a : WithTop ℝ)) (hxy : (a : WithTop ℝ) < v (x - y)) (N : ℕ) :
    ((N * a : ℝ) : WithTop ℝ) < v (x ^ N - y ^ N) := by
  have hx : (a : WithTop ℝ) ≤ v x := by
    have h1 := v.map_add y (x - y)
    rw [add_sub_cancel] at h1
    exact le_trans (le_min hy.ge hxy.le) h1
  induction N with
  | zero => simp
  | succ N ih =>
    have e : x ^ (N + 1) - y ^ (N + 1) = x * (x ^ N - y ^ N) + (x - y) * y ^ N := by ring
    rw [e]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
    · rw [v.map_mul]
      have : (((N + 1 : ℕ) * a : ℝ) : WithTop ℝ) = (a : WithTop ℝ) + ((N * a : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_add]
        congr 1
        push_cast
        ring
      rw [this]
      exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hx ih
    · rw [v.map_mul, v.map_pow, hy]
      have : (((N + 1 : ℕ) * a : ℝ) : WithTop ℝ) = (a : WithTop ℝ) + N • (a : WithTop ℝ) := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
        congr 1
        rw [nsmul_eq_mul]
        push_cast
        ring
      rw [this]
      exact WithTop.add_lt_add_right (by rw [← WithTop.coe_nsmul]; exact WithTop.coe_ne_top) hxy

theorem centreLemma_prod_add {F ι : Type*} [Field F] (v : RealValuation F) (s : Finset ι)
    (x y : ι → F) (a : ι → ℝ) (hx : ∀ i ∈ s, v (x i) = (a i : WithTop ℝ))
    (hy : ∀ i ∈ s, (a i : WithTop ℝ) < v (y i)) :
    ((∑ i ∈ s, a i : ℝ) : WithTop ℝ) < v (∏ i ∈ s, (x i + y i) - ∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih' := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    have hxi := hx i (Finset.mem_insert_self i s)
    have hyi := hy i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : (x i + y i) * ∏ j ∈ s, (x j + y j) - x i * ∏ j ∈ s, x j =
        (x i + y i) * (∏ j ∈ s, (x j + y j) - ∏ j ∈ s, x j) + y i * ∏ j ∈ s, x j := by ring
    rw [e, WithTop.coe_add]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
    · rw [v.map_mul, v.map_add_eq_of_lt_left (hxi ▸ hyi), hxi]
      exact WithTop.add_lt_add_left WithTop.coe_ne_top ih'
    · rw [v.map_mul, centreLemma_map_prod, Finset.sum_congr rfl fun j hj =>
        hx j (Finset.mem_insert_of_mem hj), ← WithTop.coe_sum]
      exact WithTop.add_lt_add_right WithTop.coe_ne_top hyi

theorem centreLemma_sum_lt {ι : Type*} [DecidableEq ι] (F S : Finset ι) (x : ι → ℝ) (t : ℝ)
    (hF : ∀ i ∈ F, x i < t) (hS : ∀ i ∈ S, i ∉ F → t ≤ x i) (hcard : S.card = F.card)
    (hne : S ≠ F) : ∑ i ∈ F, x i < ∑ i ∈ S, x i := by
  have h1 := Finset.sum_sdiff (f := x) (Finset.inter_subset_left : S ∩ F ⊆ S)
  have h2 := Finset.sum_sdiff (f := x) (Finset.inter_subset_right : S ∩ F ⊆ F)
  have c1 := Finset.card_sdiff_add_card_inter S F
  have c2 := Finset.card_sdiff_add_card_inter F S
  rw [Finset.inter_comm] at c2
  have hsd : S \ (S ∩ F) = S \ F := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hfd : F \ (S ∩ F) = F \ S := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hsd] at h1
  rw [hfd] at h2
  have hcd : (S \ F).card = (F \ S).card := by omega
  have hne' : (F \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finset.sdiff_eq_empty_iff_subset] at h0
    exact hne (Finset.eq_of_subset_of_card_le h0 hcard.le).symm
  have hlo : (S \ F).card • t ≤ ∑ i ∈ S \ F, x i :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => hS i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2
  have hhi : ∑ i ∈ F \ S, x i < ∑ i ∈ F \ S, t :=
    Finset.sum_lt_sum_of_nonempty hne' fun i hi => hF i (Finset.mem_sdiff.1 hi).1
  rw [Finset.sum_const, hcd.symm] at hhi
  linarith

theorem centreLemma_degree_pow {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k} (hφ : ∀ s, φ (C.Y s) = X s)
    (w : MvPowerSeries σ k) (La o : ℝ) (hw : centreValuation C w = ((La : ℝ) : WithTop ℝ))
    (hlow : ∀ β, coeff β (φ w) ≠ 0 → exponentWeight C.w β = La → o ≤ (β.degree : ℝ)) :
    ∀ (N : ℕ) (β : σ →₀ ℕ), coeff β ((φ w) ^ N) ≠ 0 → exponentWeight C.w β ≤ N * La →
      N * o ≤ (β.degree : ℝ) := by
  classical
  intro N
  induction N with
  | zero =>
    intro β _ _
    simp only [Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  | succ N ih =>
    intro β hβ hwβ
    rw [pow_succ, MvPowerSeries.coeff_mul] at hβ
    obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have hq1 : coeff q.1 ((φ w) ^ N) ≠ 0 := left_ne_zero_of_mul hq0
    have hq2 : coeff q.2 (φ w) ≠ 0 := right_ne_zero_of_mul hq0
    have hsum : q.1 + q.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have hw1 : N * La ≤ exponentWeight C.w q.1 := by
      have hN : centreValuation C (w ^ N) = ((N * La : ℝ) : WithTop ℝ) := by
        rw [(centreValuation C).map_pow, hw, ← WithTop.coe_nsmul, nsmul_eq_mul]
      exact (centreLemma_le_iff C hφ (N * La) (w ^ N)).1 hN.ge q.1 (by rwa [map_pow])
    have hw2 : La ≤ exponentWeight C.w q.2 := (centreLemma_le_iff C hφ La w).1 hw.ge q.2 hq2
    have hadd : exponentWeight C.w β = exponentWeight C.w q.1 + exponentWeight C.w q.2 := by
      rw [← hsum, exponentWeight_add]
    push_cast at hwβ
    have h1 := ih q.1 hq1 (by linarith)
    have h2 := hlow q.2 hq2 (by linarith)
    rw [← hsum, map_add]
    push_cast
    linarith

theorem centreLemma_weight_vZ {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}
    (P : ProjectedData g S) (Z : ℝ≥0) (β : Fin (n + 1) →₀ ℕ) :
    exponentWeight (P.vZ Z).w β = exponentWeight (P.vZ 0).w β + (Z : ℝ) * β.degree := by
  simp only [exponentWeight, ProjectedData.vZ, NNReal.coe_zero, add_zero, mul_add,
    Finset.sum_add_distrib, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem centreLemma_weightPart_coeff {σ k : Type*} [Fintype σ] [Field k] (om : σ → ℝ)
    (t a : ℝ) (Pl : Polynomial (MvPowerSeries σ k)) (i : ℕ) (β : σ →₀ ℕ) :
    coeff β ((tauDerivation_weightPart om t a Pl).coeff i) =
      if exponentWeight om β + i * t = a then coeff β (Pl.coeff i) else 0 := by
  classical
  have key : (tauDerivation_weightPart om t a Pl).coeff i =
      if i ∈ Pl.support then (fun β => if exponentWeight om β + i * t = a then
        MvPowerSeries.coeff β (Pl.coeff i) else 0 : MvPowerSeries σ k) else 0 := by
    unfold tauDerivation_weightPart
    rw [Polynomial.finsetSum_coeff]
    by_cases h1 : i ∈ Pl.support
    · refine (Finset.sum_eq_single (f := fun b => ((Polynomial.monomial b) (fun β =>
          if exponentWeight om β + b * t = a then MvPowerSeries.coeff β (Pl.coeff b) else 0 :
          MvPowerSeries σ k)).coeff i) i (fun b _ hb => Polynomial.coeff_monomial_of_ne _ hb.symm)
        (fun hi => absurd h1 hi)).trans ?_
      rw [Polynomial.coeff_monomial_same, if_pos h1]
    · refine (Finset.sum_eq_zero (fun b hb => Polynomial.coeff_monomial_of_ne (R := MvPowerSeries σ k) _ fun h => h1 (by
        subst h
        exact hb))).trans ?_
      rw [if_neg h1]
      rfl
  rw [key]
  by_cases h1 : i ∈ Pl.support
  · rw [if_pos h1]
    rfl
  · rw [if_neg h1, Polynomial.notMem_support_iff.1 h1]
    simp only [map_zero, ite_self]
    rfl

theorem centreLemma_le_of_rootGaussValue {A : Type*} [CommRing A] (v : RealValuation A) (R a : ℝ)
    (g : Polynomial A) (h : rootGaussValue v 0 R g = (a : WithTop ℝ)) (i : ℕ) :
    (a : WithTop ℝ) ≤ v (g.coeff i) + ((i * R : ℝ) : WithTop ℝ) := by
  classical
  unfold rootGaussValue at h
  simp only [map_zero, add_zero, Polynomial.comp_X] at h
  by_cases hi : i ∈ g.support
  · rw [← h]
    exact Finset.inf_le hi
  · rw [Polynomial.notMem_support_iff.1 hi, AddValuation.map_zero, top_add]
    exact le_top

theorem centreLemma_polyDegree_mul {σ k : Type*} [Field k] (f g : MvPolynomial σ k) (d1 d2 : ℕ)
    (hf : ∀ β ∈ f.support, d1 ≤ β.degree) (hg : ∀ β ∈ g.support, d2 ≤ β.degree) :
    ∀ β ∈ (f * g).support, d1 + d2 ≤ β.degree := by
  classical
  intro β hβ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul f g hβ)
  rw [map_add]
  exact Nat.add_le_add (hf x hx) (hg y hy)

theorem centreLemma_polyDegree_pow {σ k : Type*} [Field k] (f : MvPolynomial σ k)
    (hf : ∀ β ∈ f.support, 1 ≤ β.degree) (N : ℕ) : ∀ β ∈ (f ^ N).support, N ≤ β.degree := by
  induction N with
  | zero => intro β _; exact Nat.zero_le _
  | succ N ih =>
    rw [pow_succ]
    exact centreLemma_polyDegree_mul _ _ N 1 ih hf

theorem centreLemma_constantCoeff_symm {σ k : Type*} [Field k]
    (φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) {x : MvPowerSeries σ k}
    (hx : constantCoeff x = 0) : constantCoeff (φ.symm x) = 0 := by
  by_contra hne
  have hu : IsUnit (φ.symm x) := MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hne)
  have hu' : IsUnit x := by simpa using hu.map φ
  exact (MvPowerSeries.isUnit_iff_constantCoeff.1 hu').ne_zero hx

theorem centreLemma_weight_pos {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    {β : σ →₀ ℕ} (hβ : β ≠ 0) : 0 < exponentWeight w β := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ (Finsupp.ext h)
  have hpos : 0 < (β i : ℝ) * w i := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hw i)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun s => (β s : ℝ) * w s)
    (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s).le) (Finset.mem_univ i))

theorem centreLemma_finite_weight_le {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 < w s)
    (a : ℝ) : {β : σ →₀ ℕ | exponentWeight w β ≤ a}.Finite := by
  classical
  refine ((Fintype.piFinset fun s => Finset.range (⌊a / w s⌋₊ + 1)).finite_toSet.image
    (fun f => Finsupp.equivFunOnFinite.symm f)).subset ?_
  intro β hβ
  refine ⟨⇑β, ?_, Finsupp.equivFunOnFinite_symm_coe β⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro s
  rw [Finset.mem_range]
  have h1 : (β s : ℝ) * w s ≤ a := le_trans (Finset.single_le_sum
    (f := fun s => (β s : ℝ) * w s) (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s).le)
    (Finset.mem_univ s)) hβ
  have h2 : (β s : ℝ) ≤ a / w s := by rw [le_div_iff₀ (hw s)]; exact h1
  exact Nat.lt_succ_of_le (Nat.le_floor h2)

theorem centreLemma_hasseDeriv_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (i : ℕ) (Pl : Polynomial R) :
    (Polynomial.hasseDeriv i Pl).map f = Polynomial.hasseDeriv i (Pl.map f) := by
  ext j
  rw [Polynomial.coeff_map, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, map_mul,
    map_natCast, Polynomial.coeff_map]

theorem centreLemma_ringHom_eq_eval₂ {R T : Type*} [CommRing R] [CommRing T]
    (f : Polynomial R →+* T) (Q : Polynomial R) :
    f Q = Q.eval₂ (f.comp Polynomial.C) (f Polynomial.X) := by
  have h : f = Polynomial.eval₂RingHom (f.comp Polynomial.C) (f Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  conv_lhs => rw [h]
  rfl

theorem centreLemma_coe_le_of_add {a b : ℝ} {x : WithTop ℝ}
    (h : (a : WithTop ℝ) ≤ x + (b : WithTop ℝ)) : ((a - b : ℝ) : WithTop ℝ) ≤ x := by
  induction x with
  | top => exact le_top
  | coe x =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.2 (by linarith)

theorem centreLemma_add_le_of_coe {a b : ℝ} {x : WithTop ℝ}
    (h : (a : WithTop ℝ) ≤ x) : ((a + b : ℝ) : WithTop ℝ) ≤ x + (b : WithTop ℝ) := by
  induction x with
  | top => simp
  | coe x =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    linarith [WithTop.coe_le_coe.1 h]

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

theorem RootCluster.centreLemma_nuHat_algebraMap (RC : RootCluster D)
    (c : MvPowerSeries (Fin (n + 1)) S.k) :
    RC.nuHat (algebraMap _ _ c) = centreValuation (P.vZ (P.zPrime ep0)) c := by
  rw [RC.nuHat_ext c, (P.rootSetting_spec _ _).2.2.2.2.2.2.2.1]

theorem RootCluster.exists_best (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl)
    (hle : ∀ c : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c) ≤ ((S.maxWeight : ℝ) : WithTop ℝ)) :
    ∃ (c : MvPowerSeries (Fin (n + 1)) S.k) (tstar : ℝ), constantCoeff c = 0 ∧
      RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar ∧
      (∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
        RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ)) ∧
      tstar ≤ S.maxWeight ∧
      ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
        centreValuation (P.vZ (P.zPrime ep0)) c := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable (P.vZ (P.zPrime ep0)).Y).1
    (P.vZ (P.zPrime ep0)).isParameters
  set f : MvPowerSeries (Fin (n + 1)) S.k → WithTop ℝ :=
    fun c => RC.nuHat (RC.th a0 - algebraMap _ _ c) with hf
  set Vf : Set ℝ := Set.range (exponentWeight (P.vZ (P.zPrime ep0)).w) ∩ Set.Iic S.maxWeight
  have hVf : Vf.Finite := Centre.finite_exponentWeight_le _ (P.vZ (P.zPrime ep0)).nonneg _
  have key : ∀ c c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 → f c < f c' →
      ∃ x ∈ Vf, f c = (x : WithTop ℝ) := by
    intro c c' hc' hlt
    have hsub : algebraMap _ (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) (c' - c) =
        (RC.th a0 - algebraMap _ _ c) - (RC.th a0 - algebraMap _ _ c') := by
      rw [map_sub]
      ring
    have hv : RC.nuHat (algebraMap _ _ (c' - c)) = f c := by
      rw [hsub]
      exact RC.nuHat.map_sub_eq_of_lt_left hlt
    have hne : c' - c ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨b, -, hb⟩ := centreLemma_exists_eq_weight (P.vZ (P.zPrime ep0)) hφ hne
    rw [RC.centreLemma_nuHat_algebraMap, hb] at hv
    refine ⟨_, ⟨⟨b, rfl⟩, ?_⟩, hv.symm⟩
    have := (hlt.trans_le (hle c' hc'))
    rw [← hv] at this
    exact WithTop.coe_le_coe.1 this.le
  have hex : ∃ c, constantCoeff c = 0 ∧ ∀ c', constantCoeff c' = 0 → f c' ≤ f c := by
    by_contra hno
    push Not at hno
    set Vals : Set ℝ := {x | x ∈ Vf ∧ ∃ c, constantCoeff c = 0 ∧ f c = (x : WithTop ℝ)}
    have hV : Vals.Finite := hVf.subset fun x hx => hx.1
    obtain ⟨c1, hc1, hlt1⟩ := hno 0 (map_zero _)
    obtain ⟨x0, hx0, hfx0⟩ := key 0 c1 hc1 hlt1
    have hne : Vals.Nonempty := ⟨x0, hx0, 0, map_zero _, hfx0⟩
    obtain ⟨hM, cM, hcM, hfM⟩ := hV.mem_toFinset.1 (Finset.max'_mem _ (hV.toFinset_nonempty.2 hne))
    obtain ⟨c2, hc2, hlt2⟩ := hno cM hcM
    obtain ⟨c3, hc3, hlt3⟩ := hno c2 hc2
    obtain ⟨x2, hx2, hfx2⟩ := key c2 c3 hc3 hlt3
    have hle2 : x2 ≤ hV.toFinset.max' (hV.toFinset_nonempty.2 hne) :=
      Finset.le_max' _ _ (hV.mem_toFinset.2 ⟨hx2, c2, hc2, hfx2⟩)
    rw [hfM, hfx2] at hlt2
    exact absurd (WithTop.coe_lt_coe.1 hlt2) (not_lt.2 hle2)
  obtain ⟨c, hc, hmax⟩ := hex
  have hfc : f c ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hle c hc)
  obtain ⟨tstar, htstar⟩ := WithTop.ne_top_iff_exists.1 hfc
  have hth : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0) := by
    have := RC.Kl_sub ha0
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hf0 : f 0 = RC.nuHat (RC.th a0) := by simp [hf]
  refine ⟨c, tstar, hc, htstar.symm, fun c' hc' => htstar ▸ hmax c' hc', ?_, ?_⟩
  · exact WithTop.coe_le_coe.1 (htstar ▸ hle c hc)
  · rw [← RC.centreLemma_nuHat_algebraMap]
    have h1 := RC.nuHat.map_sub (RC.th a0) (RC.th a0 - algebraMap _ _ c)
    rw [sub_sub_cancel] at h1
    refine lt_of_lt_of_le (lt_min hth ?_) h1
    exact hth.trans_le (hf0 ▸ hmax 0 (map_zero _))

theorem RootCluster.farSum_lt (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (tstar : ℝ) (hc : constantCoeff c = 0)
    (hbest : RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar)
    (hmax : ∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ))
    (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c) :
    RC.Kl.card ≤ D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card ∧
      (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card < RC.Kl.card ∧
      (∑ a ∈ rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar,
          RC.nuHat (RC.th a - algebraMap _ _ c)) +
        ((((D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card : ℕ) : ℝ) *
          S.maxWeight : ℝ) : WithTop ℝ) <
      ((D.a + 2 * (D.N * D.j0 : ℕ) * sc.Xs : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨hK87, -, hRplus⟩ := RC.card_bounds h
  set F := rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar with hF
  set s : Fin D.W.natDegree → WithTop ℝ := fun a => RC.nuHat (RC.th a - algebraMap _ _ c) with hs
  have hmemF : ∀ a, a ∈ F ↔ s a < (tstar : WithTop ℝ) := fun a => by
    simp [hF, rootsBelow, hs]
  have hKl : ∀ a ∈ RC.Kl, (tstar : WithTop ℝ) ≤ s a := by
    intro a ha
    have h1 := RC.nuHat.map_add (RC.th a - RC.th a0) (RC.th a0 - algebraMap _ _ c)
    rw [sub_add_sub_cancel] at h1
    refine le_trans (le_min ?_ hbest.ge) h1
    exact le_trans (WithTop.coe_le_coe.2 (htR.trans hRplus.le)) (RC.Kl_close a ha a0 ha0)
  have hdisj : Disjoint RC.Kl F :=
    Finset.disjoint_left.2 fun a ha haF => (not_lt.2 (hKl a ha)) ((hmemF a).1 haF)
  have hcardKF : RC.Kl.card + F.card ≤ D.W.natDegree := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (RC.Kl ∪ F)
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : ((RC.Kl.card : ℕ) : ℝ) + (F.card : ℝ) ≤ (D.W.natDegree : ℝ) := by exact_mod_cast hcardKF
    have h2 : (0 : ℝ) ≤ RC.Kl.card := Nat.cast_nonneg _
    have h3 : (F.card : ℝ) < RC.Kl.card := by linarith
    exact_mod_cast h3
  · set t1 : ℝ := S.maxWeight - 100 * sc.Xs with ht1
    have hth : ((t1 : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0) := by
      have := RC.Kl_sub ha0
      simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have ht1s : t1 ≤ tstar := by
      have := hmax 0 (map_zero _)
      simp only [map_zero, sub_zero] at this
      exact (WithTop.coe_lt_coe.1 (hth.trans_le this)).le
    have hnuc : ((t1 : ℝ) : WithTop ℝ) < RC.nuHat (algebraMap _ _ c) := by
      rw [RC.centreLemma_nuHat_algebraMap]
      exact hnu
    obtain ⟨-, -, -, -, hprof, -, -⟩ := D.profile h RC.nuHat RC.nuHat_ext RC.th RC.th_spec
    set gg : Fin D.W.natDegree → ℝ := fun a => WithTop.untopD 0 (min (RC.nuHat (RC.th a)) (t1 : WithTop ℝ))
    set mm : Fin D.W.natDegree → ℝ := fun a => WithTop.untopD 0 (min (s a) (tstar : WithTop ℝ))
    have hgg : ∀ a, ((gg a : ℝ) : WithTop ℝ) = min (RC.nuHat (RC.th a)) (t1 : WithTop ℝ) :=
      fun a => centreLemma_coe_untop' (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
    have hmm : ∀ a, ((mm a : ℝ) : WithTop ℝ) = min (s a) (tstar : WithTop ℝ) :=
      fun a => centreLemma_coe_untop' (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
    have hprof' : (∑ a, gg a) + 100 * D.W.natDegree * sc.Xs <
        D.a + 2 * (D.N * D.j0 : ℕ) * sc.Xs := by
      have e : rootProfile RC.nuHat RC.th t1 = ((∑ a, gg a : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_sum]
        exact Finset.sum_congr rfl fun a _ => (hgg a).symm
      rw [e, ← WithTop.coe_add, WithTop.coe_lt_coe] at hprof
      exact hprof
    have hle_mm : ∀ a, mm a ≤ gg a + (tstar - t1) := by
      intro a
      have h1 := centreLemma_min_le_add (x := s a) ht1s
      rw [hs, centreLemma_min_sub_eq RC.nuHat _ _ _ hnuc] at h1
      rw [← hmm a, ← hgg a, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    have hmF : ∀ a ∈ F, s a = ((mm a : ℝ) : WithTop ℝ) := by
      intro a ha
      rw [hmm a, min_eq_left ((hmemF a).1 ha).le]
    have hmFc : ∀ a ∉ F, mm a = tstar := by
      intro a ha
      have h1 : (tstar : WithTop ℝ) ≤ s a := not_lt.1 fun h' => ha ((hmemF a).2 h')
      have := hmm a
      rw [min_eq_right h1] at this
      exact WithTop.coe_inj.1 this
    have hsplit : (∑ a, mm a) = (∑ a ∈ F, mm a) + (D.W.natDegree - F.card : ℕ) * tstar := by
      rw [← Finset.sum_add_sum_compl F mm, Finset.sum_congr rfl fun a ha => hmFc a (Finset.mem_compl.1 ha)]
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
    have hsum_le : (∑ a, mm a) ≤ (∑ a, gg a) + D.W.natDegree * (tstar - t1) := by
      calc (∑ a, mm a) ≤ ∑ a, (gg a + (tstar - t1)) := Finset.sum_le_sum fun a _ => hle_mm a
        _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hFle : F.card ≤ D.W.natDegree := by omega
    have hcast : ((D.W.natDegree - F.card : ℕ) : ℝ) = D.W.natDegree - F.card := Nat.cast_sub hFle
    have hsF : (∑ a ∈ F, s a) = ((∑ a ∈ F, mm a : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl hmF
    rw [hsF, ← WithTop.coe_add, WithTop.coe_lt_coe]
    rw [hcast] at hsplit ⊢
    have hR : 0 ≤ S.maxWeight - tstar := by linarith
    have hFc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    have hmul : ((D.W.natDegree : ℝ) - F.card) * (S.maxWeight - tstar) ≤
        (D.W.natDegree : ℝ) * (S.maxWeight - tstar) := by nlinarith
    nlinarith

theorem RootCluster.exists_low_monomial (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (tstar : ℝ) (hc : constantCoeff c = 0)
    (hbest : RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar)
    (hmax : ∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ))
    (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i) :
    ∃ β : Fin (n + 1) →₀ ℕ,
      coeff β (φ ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff
        (D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card))) ≠ 0 ∧
      centreValuation (P.vZ (P.zPrime ep0)) ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff
        (D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card)) =
        ((exponentWeight (fun i => P.b i + (P.zPrime ep0 : ℝ)) β : ℝ) : WithTop ℝ) ∧
      (β.degree : ℝ) < 2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hKj, hmK, hsum⟩ := RC.farSum_lt h a0 ha0 c tstar hc hbest hmax htR hnu
  obtain ⟨-, hZX, -, -, hX, -, -, -⟩ := h.numbers
  have hZ : (0 : ℝ) < (P.zPrime ep0 : ℝ) := by
    rw [zPrime, Real.coe_toNNReal _ (by linarith)]
    linarith
  set alg := algebraMap (MvPowerSeries (Fin (n + 1)) S.k)
    (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) with halg
  set F := rootsBelow RC.nuHat RC.th (alg c) tstar with hF
  set m := F.card with hm
  set jj := D.W.natDegree - m with hjj
  set u : Fin D.W.natDegree → RootClosure (MvPowerSeries (Fin (n + 1)) S.k) :=
    fun a => RC.th a - alg c with hu
  set s : Fin D.W.natDegree → WithTop ℝ := fun a => RC.nuHat (u a) with hs
  have hmemF : ∀ a, a ∈ F ↔ s a < (tstar : WithTop ℝ) := fun a => by
    simp [hF, rootsBelow, hs, hu]
  have hmr : m ≤ D.W.natDegree := by simpa using Finset.card_le_univ F
  have hmj : m < jj := lt_of_lt_of_le hmK hKj
  have hrmj : (D.W.natDegree : ℝ) = (m : ℝ) + (jj : ℝ) := by
    have : D.W.natDegree = m + jj := by omega
    exact_mod_cast this
  set sp : Fin D.W.natDegree → ℝ := fun a => WithTop.untopD 0 (min (s a) (tstar : WithTop ℝ))
    with hsp
  have hsp_coe : ∀ a, ((sp a : ℝ) : WithTop ℝ) = min (s a) (tstar : WithTop ℝ) := fun a =>
    centreLemma_coe_untop' (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hspF : ∀ a ∈ F, s a = ((sp a : ℝ) : WithTop ℝ) := fun a ha => by
    rw [hsp_coe a, min_eq_left ((hmemF a).1 ha).le]
  have hspFlt : ∀ a ∈ F, sp a < tstar := fun a ha => by
    have := (hmemF a).1 ha
    rw [hspF a ha] at this
    exact WithTop.coe_lt_coe.1 this
  have hspFc : ∀ a, a ∉ F → sp a = tstar := fun a ha => by
    have h1 : (tstar : WithTop ℝ) ≤ s a := not_lt.1 fun h' => ha ((hmemF a).2 h')
    have := hsp_coe a
    rw [min_eq_right h1] at this
    exact WithTop.coe_inj.1 this
  have hsp_le : ∀ a, sp a ≤ tstar := fun a => by
    have := (hsp_coe a).symm ▸ (min_le_right (s a) (tstar : WithTop ℝ))
    exact WithTop.coe_le_coe.1 this
  have hs_ge : ∀ a, ((sp a : ℝ) : WithTop ℝ) ≤ s a := fun a => (hsp_coe a).symm ▸ min_le_left _ _
  set La : ℝ := ∑ a ∈ F, sp a with hLa
  have hsumF : (∑ a ∈ F, s a) = ((La : ℝ) : WithTop ℝ) := by
    rw [hLa, WithTop.coe_sum]
    exact Finset.sum_congr rfl hspF
  have hLa_lt : La + jj * S.maxWeight < D.a + 2 * (D.N * D.j0 : ℕ) * sc.Xs := by
    have h1 : (∑ a ∈ F, RC.nuHat (RC.th a - alg c)) = ((La : ℝ) : WithTop ℝ) := hsumF
    rw [h1, ← WithTop.coe_add, WithTop.coe_lt_coe] at hsum
    exact hsum
  have hsp_all : (∑ a, sp a) = La + jj * tstar := by
    rw [← Finset.sum_add_sum_compl F sp,
      Finset.sum_congr rfl fun a ha => hspFc a (Finset.mem_compl.1 ha),
      Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]

  have hmap : (D.W.comp (Polynomial.X + Polynomial.C c)).map alg =
      ∏ a, (Polynomial.X - Polynomial.C (u a)) := by
    rw [Polynomial.map_comp, RC.th_spec, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, hu, map_sub]
    ring
  have hcoef : ∀ i, i ≤ D.W.natDegree → alg ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff i) =
      (-1) ^ (D.W.natDegree - i) * ∑ T ∈ Finset.powersetCard (D.W.natDegree - i)
        (Finset.univ : Finset (Fin D.W.natDegree)), ∏ a ∈ T, u a := by
    intro i hi
    rw [← Polynomial.coeff_map, hmap]
    have e1 : (∏ a, (Polynomial.X - Polynomial.C (u a))) =
        ((Finset.univ.val.map u).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.map_map]
      rfl
    rw [e1, Multiset.prod_X_sub_C_coeff _ (by simp [hi])]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [Finset.esymm_map_val]
  set Wj := (D.W.comp (Polynomial.X + Polynomial.C c)).coeff jj with hWj
  set PC := Finset.powersetCard m (Finset.univ : Finset (Fin D.W.natDegree)) with hPC
  set sig := ∑ T ∈ PC, ∏ a ∈ T, u a with hsig
  set pi := ∏ a ∈ F, u a with hpidef
  have halgW : alg Wj = (-1) ^ m * sig := by
    have e1 : D.W.natDegree - jj = m := by omega
    rw [hWj, hcoef jj (by omega), e1]
  have hFPC : F ∈ PC := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  have hpi : RC.nuHat pi = ((La : ℝ) : WithTop ℝ) := by
    rw [hpidef, centreLemma_map_prod]
    exact hsumF
  have hT : ∀ T ∈ PC, T ≠ F → La < ∑ a ∈ T, sp a := fun T hT hne =>
    centreLemma_sum_lt F T sp tstar hspFlt (fun i _ hi => (hspFc i hi).ge)
      (Finset.mem_powersetCard.1 hT).2 hne
  have hpiT : ∀ T ∈ PC, T ≠ F → ((La : ℝ) : WithTop ℝ) < RC.nuHat (∏ a ∈ T, u a) := by
    intro T hT' hne
    rw [centreLemma_map_prod]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (hT T hT' hne)) ?_
    rw [WithTop.coe_sum]
    exact Finset.sum_le_sum fun a _ => hs_ge a
  have hsigpi : ((La : ℝ) : WithTop ℝ) < RC.nuHat (sig - pi) := by
    rw [hsig, hpidef, ← Finset.sum_erase_eq_sub hFPC]
    exact RC.nuHat.map_lt_sum WithTop.coe_ne_top fun T hT' =>
      hpiT T (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT')
  have hsigv : RC.nuHat sig = ((La : ℝ) : WithTop ℝ) := by
    have e1 : sig = pi + (sig - pi) := by ring
    rw [e1, RC.nuHat.map_add_eq_of_lt_left (hpi ▸ hsigpi), hpi]
  have hnuW : centreValuation (P.vZ (P.zPrime ep0)) Wj = ((La : ℝ) : WithTop ℝ) := by
    rw [← RC.centreLemma_nuHat_algebraMap, halgW, RC.nuHat.map_mul, centreLemma_neg_one_pow,
      zero_add, hsigv]

  obtain ⟨Wt, hWtm, hWtd, hWtr, hWtv⟩ := P.rootSetting_exists_lift (P.zPrime ep0) pr.c0
    pr.constantCoeff_c0 D.W D.isWeierstrass h.weights_pos
  have hspec := P.rootSetting_spec (P.zPrime ep0) pr.c0
  have ha_nn : 0 ≤ D.a := by
    rw [D.a_eq]
    exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have haW : (D.a : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).nuKO Wt := by
    rw [hWtv, centreLemma_coe_le_toWithTop]
    exact D.ubar_W
  have hthW : ((P.rootSetting (P.zPrime ep0) pr.c0).redPoly Wt).map alg =
      ∏ a, (Polynomial.X - Polynomial.C (RC.th a)) := by
    rw [hWtr]
    exact RC.th_spec
  have hlen : ∀ i : ↥PC, (i.1 ×ˢ i.1ᶜ).toList.length = m * jj := by
    intro i
    rw [Finset.length_toList, Finset.card_product, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.1 i.2).2]
  have hcount : ∀ (i : ↥PC) (a : Fin D.W.natDegree),
      ((i.1 ×ˢ i.1ᶜ).toList.filter fun q => q.1 = a ∨ q.2 = a).length ≤ jj := by
    intro i a
    have hl : ((i.1 ×ˢ i.1ᶜ).toList.filter fun q => q.1 = a ∨ q.2 = a).length =
        ((i.1 ×ˢ i.1ᶜ).filter fun q => q.1 = a ∨ q.2 = a).card := by
      rw [← Multiset.coe_card, ← Multiset.filter_coe, Finset.coe_toList]
      rfl
    have hci : i.1.card = m := (Finset.mem_powersetCard.1 i.2).2
    rw [hl]
    by_cases ha : a ∈ i.1
    · calc _ ≤ ({a} ×ˢ i.1ᶜ).card := Finset.card_le_card fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq
            simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
            rcases hq with ⟨⟨h1, h2⟩, h3 | h3⟩
            · exact ⟨h3, h2⟩
            · exact absurd (h3 ▸ ha) h2
        _ = jj := by
          rw [Finset.card_product, Finset.card_singleton, Finset.card_compl, Fintype.card_fin, hci,
            one_mul]
    · calc _ ≤ (i.1 ×ˢ {a}).card := Finset.card_le_card fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq
            simp only [Finset.mem_product, Finset.mem_singleton]
            rcases hq with ⟨⟨h1, h2⟩, h3 | h3⟩
            · exact absurd (h3 ▸ h1) ha
            · exact ⟨h1, h3⟩
        _ ≤ jj := by
          rw [Finset.card_product, Finset.card_singleton, hci, mul_one]
          exact hmj.le
  have hsym : (∑ i : ↥PC, ((i.1 ×ˢ i.1ᶜ).toList.map fun q =>
      (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin D.W.natDegree) ℤ)).prod).IsSymmetric := by
    intro σ
    simp only [Finset.prod_map_toList]
    rw [Finset.sum_coe_sort PC (fun T => ∏ q ∈ T ×ˢ Tᶜ,
      (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin D.W.natDegree) ℤ)), map_sum]
    simp only [map_prod, map_sub, MvPolynomial.rename_X]
    refine Finset.sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT'
      simp only [hPC, Finset.mem_coe, Finset.mem_powersetCard] at hT' ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'.2⟩
    · intro T hT'
      simp only [hPC, Finset.mem_coe, Finset.mem_powersetCard] at hT' ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'.2⟩
    · intro T _
      ext x
      simp [Finset.mem_map_equiv]
    · intro T _
      ext x
      simp [Finset.mem_map_equiv]
    · intro T _
      refine Finset.prod_nbij' (fun q => (σ q.1, σ q.2)) (fun q => (σ.symm q.1, σ.symm q.2))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl, Finset.mem_map_equiv,
          Equiv.symm_apply_apply] at hq ⊢
        exact hq
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_compl, Finset.mem_map_equiv]
          at hq ⊢
        exact hq
      · intro q _
        simp
      · intro q _
        simp
      · intro q _
        rfl
  obtain ⟨e, he, hve⟩ := (P.rootSetting (P.zPrime ep0) pr.c0).vb_ge_of_symmetric_differences
    (F := RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) Wt hWtm hWtd RC.th hthW D.a haW
    (ι := ↥PC) (fun i => (i.1 ×ˢ i.1ᶜ).toList) (m * jj) jj hlen hcount hsym
  rw [hspec.2.2.1, hspec.2.2.2.2.2.1] at hve
  have he' : alg e = ∑ T ∈ PC, ∏ q ∈ T ×ˢ Tᶜ, (RC.th q.1 - RC.th q.2) := by
    rw [he]
    simp only [Finset.prod_map_toList]
    exact Finset.sum_coe_sort PC (fun T => ∏ q ∈ T ×ˢ Tᶜ, (RC.th q.1 - RC.th q.2))

  have hES : ∀ T ∈ PC, T ≠ F → ((jj * La : ℝ) : WithTop ℝ) <
      RC.nuHat (∏ q ∈ T ×ˢ Tᶜ, (RC.th q.1 - RC.th q.2)) := by
    intro T hT' hne
    have hTc : T.card = m := (Finset.mem_powersetCard.1 hT').2
    have hpair : ∀ q : Fin D.W.natDegree × Fin D.W.natDegree,
        ((sp q.1 + sp q.2 - tstar : ℝ) : WithTop ℝ) ≤ RC.nuHat (RC.th q.1 - RC.th q.2) := by
      intro q
      have e1 : RC.th q.1 - RC.th q.2 = u q.1 - u q.2 := by simp [hu]
      rw [e1]
      refine le_trans ?_ (RC.nuHat.map_sub _ _)
      refine le_min ((WithTop.coe_le_coe.2 ?_).trans (hs_ge q.1))
        ((WithTop.coe_le_coe.2 ?_).trans (hs_ge q.2))
      · linarith [hsp_le q.2]
      · linarith [hsp_le q.1]
    have hTcomp : ∑ y ∈ Tᶜ, sp y = La + jj * tstar - ∑ a ∈ T, sp a := by
      rw [← hsp_all, ← Finset.sum_compl_add_sum T sp]
      ring
    have hcardTc : (Tᶜ.card : ℝ) = jj := by
      rw [Finset.card_compl, Fintype.card_fin, hTc]
    have hsumq : ∑ q ∈ T ×ˢ Tᶜ, (sp q.1 + sp q.2 - tstar) =
        (jj - m) * (∑ a ∈ T, sp a) + m * (La + jj * tstar) - m * jj * tstar := by
      rw [Finset.sum_product]
      have h1 : ∀ x, ∑ y ∈ Tᶜ, (sp x + sp y - tstar) =
          (Tᶜ.card : ℝ) * sp x + (∑ y ∈ Tᶜ, sp y) - (Tᶜ.card : ℝ) * tstar := by
        intro x
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, hTc,
        hcardTc, hTcomp]
      ring
    have hmj' : (m : ℝ) < jj := by exact_mod_cast hmj
    have hlt : jj * La < ∑ q ∈ T ×ˢ Tᶜ, (sp q.1 + sp q.2 - tstar) := by
      rw [hsumq]
      nlinarith [mul_pos (sub_pos.2 hmj') (sub_pos.2 (hT T hT' hne))]
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) ?_
    rw [centreLemma_map_prod, WithTop.coe_sum]
    exact Finset.sum_le_sum fun q _ => hpair q

  have hEF : ((jj * La : ℝ) : WithTop ℝ) <
      RC.nuHat ((∏ q ∈ F ×ˢ Fᶜ, (RC.th q.1 - RC.th q.2)) - pi ^ jj) := by
    have e1 : pi ^ jj = ∏ q ∈ F ×ˢ Fᶜ, u q.1 := by
      rw [hpidef, Finset.prod_product, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      show _ = ∏ _y ∈ Fᶜ, u x
      rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    have e2 : ∏ q ∈ F ×ˢ Fᶜ, (RC.th q.1 - RC.th q.2) = ∏ q ∈ F ×ˢ Fᶜ, (u q.1 + -u q.2) :=
      Finset.prod_congr rfl fun q _ => by simp [hu]
    have e3 : (jj : ℝ) * La = ∑ q ∈ F ×ˢ Fᶜ, sp q.1 := by
      rw [Finset.sum_product, hLa, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      show _ = ∑ _y ∈ Fᶜ, sp x
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
    have hy : ∀ q ∈ F ×ˢ Fᶜ, ((sp q.1 : ℝ) : WithTop ℝ) < RC.nuHat (-u q.2) := by
      intro q hq
      have h1 := Finset.mem_product.1 hq
      rw [RC.nuHat.map_neg]
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (hspFlt _ h1.1))
        (not_lt.1 fun h' => (Finset.mem_compl.1 h1.2) ((hmemF _).2 h'))
    have key := centreLemma_prod_add RC.nuHat (F ×ˢ Fᶜ) (fun q => u q.1) (fun q => -u q.2)
      (fun q => sp q.1) (fun q hq => hspF q.1 (Finset.mem_product.1 hq).1) hy
    beta_reduce at key
    rw [← e3, ← e1, ← e2] at key
    exact key
  have hsigj := centreLemma_pow_sub RC.nuHat sig pi La hpi hsigpi jj

  have halg_g : alg ((-1) ^ (m * jj) * Wj ^ jj) = sig ^ jj := by
    rw [map_mul, map_pow, map_pow, map_neg, map_one, halgW, mul_pow, ← pow_mul, ← mul_assoc,
      ← pow_add, Even.neg_one_pow ⟨m * jj, rfl⟩, one_mul]
  have hdiff : ((jj * La : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) (e - (-1) ^ (m * jj) * Wj ^ jj) := by
    rw [← RC.centreLemma_nuHat_algebraMap, map_sub, halg_g, he', ← Finset.add_sum_erase PC _ hFPC]
    have e4 : ∏ q ∈ F ×ˢ Fᶜ, (RC.th q.1 - RC.th q.2) +
          ∑ T ∈ PC.erase F, ∏ q ∈ T ×ˢ Tᶜ, (RC.th q.1 - RC.th q.2) - sig ^ jj =
        ((∏ q ∈ F ×ˢ Fᶜ, (RC.th q.1 - RC.th q.2)) - pi ^ jj +
          ∑ T ∈ PC.erase F, ∏ q ∈ T ×ˢ Tᶜ, (RC.th q.1 - RC.th q.2)) - (sig ^ jj - pi ^ jj) := by
      ring
    rw [e4]
    refine lt_of_lt_of_le (lt_min (lt_of_lt_of_le (lt_min hEF ?_) (RC.nuHat.map_add _ _)) hsigj)
      (RC.nuHat.map_sub _ _)
    exact RC.nuHat.map_lt_sum WithTop.coe_ne_top fun T hT' =>
      hES T (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT')
  have hgv : centreValuation (P.vZ (P.zPrime ep0)) ((-1) ^ (m * jj) * Wj ^ jj) =
      ((jj * La : ℝ) : WithTop ℝ) := by
    rw [← RC.centreLemma_nuHat_algebraMap, halg_g, RC.nuHat.map_pow, hsigv, ← WithTop.coe_nsmul,
      nsmul_eq_mul]
  have hg0 : ((-1) ^ (m * jj) * Wj ^ jj : MvPowerSeries (Fin (n + 1)) S.k) ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hgv
    exact WithTop.top_ne_coe hgv
  obtain ⟨β0, hβ0, hwβ0⟩ := centreLemma_exists_eq_weight (P.vZ (P.zPrime ep0)) hφ hg0
  have hwβ0' : exponentWeight (P.vZ (P.zPrime ep0)).w β0 = jj * La := by
    rw [hgv] at hwβ0
    exact (WithTop.coe_inj.1 hwβ0).symm
  have hβe : coeff β0 (φ e) ≠ 0 := by
    intro h0
    have h1 : coeff β0 (φ (e - (-1) ^ (m * jj) * Wj ^ jj)) ≠ 0 := by
      rw [map_sub, map_sub, h0, zero_sub, neg_ne_zero]
      exact hβ0
    have := centreLemma_le_weight (P.vZ (P.zPrime ep0)) hφ h1
    rw [hwβ0'] at this
    exact absurd (hdiff.trans_le this) (lt_irrefl _)
  have hvbe := centreLemma_le_weight (P.vZ 0) hφ hβe
  have hbound : S.maxWeight * ((m * jj : ℕ) : ℝ) - (jj : ℝ) * (D.W.natDegree * S.maxWeight - D.a) ≤
      exponentWeight (P.vZ 0).w β0 := WithTop.coe_le_coe.1 (hve.trans hvbe)
  have hβW : coeff β0 ((φ Wj) ^ jj) ≠ 0 := by
    rw [map_mul, map_pow, map_pow, map_neg, map_one] at hβ0
    rcases neg_one_pow_eq_or (MvPowerSeries (Fin (n + 1)) S.k) (m * jj) with h1 | h1
    · rwa [h1, one_mul] at hβ0
    · rw [h1, neg_one_mul, map_neg, neg_ne_zero] at hβ0
      exact hβ0
  have hdeg := centreLemma_degree_pow (P.vZ (P.zPrime ep0)) hφ Wj La
    (2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ)) hnuW
    (fun β hβ hwβ => hcon β hβ (by rw [hnuW, ← hwβ]; rfl)) jj β0 hβW (le_of_eq hwβ0')
  have hsplit := centreLemma_weight_vZ P (P.zPrime ep0) β0
  have ho : (P.zPrime ep0 : ℝ) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ)) =
      2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs := by
    field_simp
  have hZdeg := mul_le_mul_of_nonneg_left hdeg hZ.le
  have hjpos : (0 : ℝ) < jj := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hmj)
  have hkey := mul_lt_mul_of_pos_left hLa_lt hjpos
  push_cast at hbound
  have ho' : (P.zPrime ep0 : ℝ) * ((jj : ℝ) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ))) =
      (jj : ℝ) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs) := by
    rw [mul_left_comm, ho]
  have hr' : (jj : ℝ) * ((D.W.natDegree : ℝ) * S.maxWeight) =
      (jj : ℝ) * ((m : ℝ) * S.maxWeight) + (jj : ℝ) * ((jj : ℝ) * S.maxWeight) := by
    rw [hrmj]
    ring
  rw [ho'] at hZdeg
  have hfin : (jj : ℝ) * La ≥ S.maxWeight * ((m : ℝ) * jj) - (jj : ℝ) * ((D.W.natDegree : ℝ) * S.maxWeight - D.a) +
      (jj : ℝ) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs) := by
    linarith only [hbound, hsplit, hwβ0', hZdeg]
  linarith only [hfin, hr', hkey]

structure RootCluster.InitialFactorisation (RC : RootCluster D) (a0 : Fin D.W.natDegree)
    (c : MvPowerSeries (Fin (n + 1)) S.k) (tstar : ℝ)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k) where

  Ga : Type u
  [instRing : CommRing Ga]
  [instDomain : IsDomain Ga]

  ev : Polynomial (MvPolynomial (Fin (n + 1)) S.k) →+* Ga
  ev_injective : Function.Injective (ev.comp Polynomial.C)
  ev_spec : ∀ (Pl : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) (a : ℝ)
    (Q : Polynomial (MvPolynomial (Fin (n + 1)) S.k)),
    (a : WithTop ℝ) ≤ rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar Pl →
      Q.map MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart (P.vZ (P.zPrime ep0)).w tstar a (Pl.map φ.toRingHom) →
      (a : WithTop ℝ) ≤ RC.nuHat (Polynomial.aeval (RC.th a0 - algebraMap _ _ c) Pl) ∧
        (RC.nuHat (Polynomial.aeval (RC.th a0 - algebraMap _ _ c) Pl) = a ↔ ev Q ≠ 0)

  aW : ℝ
  rootGaussValue_eq : rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar
    (D.W.comp (Polynomial.X + Polynomial.C c)) = aW

  A1 : MvPolynomial (Fin (n + 1)) S.k

  B1 : MvPolynomial (Fin (n + 1)) S.k

  e : ℕ

  kk : ℕ

  Ps : Polynomial (MvPolynomial (Fin (n + 1)) S.k)

  wB : ℝ
  B1_ne_zero : B1 ≠ 0
  A1_ne_zero : A1 ≠ 0
  isRelPrime : IsRelPrime A1 B1
  homogeneous_B1 : ∀ β ∈ B1.support, exponentWeight (P.vZ (P.zPrime ep0)).w β = wB
  homogeneous_A1 : ∀ β ∈ A1.support,
    exponentWeight (P.vZ (P.zPrime ep0)).w β = wB + p ^ e * tstar
  natDegree_initial : (((Polynomial.C B1 * Polynomial.X ^ (p ^ e) - Polynomial.C A1) ^ kk * Ps)).natDegree =
    D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card
  initial_eq : ((Polynomial.C B1 * Polynomial.X ^ (p ^ e) - Polynomial.C A1) ^ kk * Ps).map
      MvPolynomial.coeToMvPowerSeries.ringHom =
    tauDerivation_weightPart (P.vZ (P.zPrime ep0)).w tstar aW
      ((D.W.comp (Polynomial.X + Polynomial.C c)).map φ.toRingHom)
  ev_Ph : ev (Polynomial.C B1 * Polynomial.X ^ (p ^ e) - Polynomial.C A1) = 0
  ev_Ps : ev Ps ≠ 0
  card_le : RC.Kl.card ≤ kk * p ^ e
  le_natDegree : kk * p ^ e ≤ D.W.natDegree
  not_pow : 1 ≤ e → ¬ ∃ f : FractionRing (MvPolynomial (Fin (n + 1)) S.k),
    f ^ p = algebraMap _ _ A1 / algebraMap _ _ B1

attribute [instance] RootCluster.InitialFactorisation.instRing
  RootCluster.InitialFactorisation.instDomain

theorem RootCluster.exists_initialFactorisation (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (tstar : ℝ) (hc : constantCoeff c = 0)
    (hbest : RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar)
    (hmax : ∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ))
    (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i) :
    Nonempty (RC.InitialFactorisation a0 c tstar φ) := by
  classical
  obtain ⟨hKj, hmK, hsum⟩ := RC.farSum_lt h a0 ha0 c tstar hc hbest hmax htR hnu
  obtain ⟨-, hZX, -, -, hX, ht1pos, -, -⟩ := h.numbers
  obtain ⟨hK87, -, hRplus⟩ := RC.card_bounds h
  have hthn : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0) := by
    have := RC.Kl_sub ha0
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have htpos : 0 < tstar := by
    have := hmax 0 (map_zero _)
    simp only [map_zero, sub_zero] at this
    have := WithTop.coe_lt_coe.1 (hthn.trans_le this)
    linarith
  have hwpos : ∀ i, 0 < (P.vZ (P.zPrime ep0)).w i := fun i => by
    show 0 < P.b i + (P.zPrime ep0 : ℝ)
    linarith [P.b_pos i, (P.zPrime ep0).2]
  set alg := algebraMap (MvPowerSeries (Fin (n + 1)) S.k)
    (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) with halg
  set F := rootsBelow RC.nuHat RC.th (alg c) tstar with hF
  set m := F.card with hm
  set jj := D.W.natDegree - m with hjj
  set u : Fin D.W.natDegree → RootClosure (MvPowerSeries (Fin (n + 1)) S.k) :=
    fun a => RC.th a - alg c with hu
  set s : Fin D.W.natDegree → WithTop ℝ := fun a => RC.nuHat (u a) with hs
  have hmemF : ∀ a, a ∈ F ↔ s a < (tstar : WithTop ℝ) := fun a => by
    simp [hF, rootsBelow, hs, hu]
  have hmr : m ≤ D.W.natDegree := by simpa using Finset.card_le_univ F
  have hmj : m < jj := lt_of_lt_of_le hmK hKj
  set sp : Fin D.W.natDegree → ℝ := fun a => WithTop.untopD 0 (min (s a) (tstar : WithTop ℝ))
    with hsp
  have hsp_coe : ∀ a, ((sp a : ℝ) : WithTop ℝ) = min (s a) (tstar : WithTop ℝ) := fun a =>
    centreLemma_coe_untop' (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hspF : ∀ a ∈ F, s a = ((sp a : ℝ) : WithTop ℝ) := fun a ha => by
    rw [hsp_coe a, min_eq_left ((hmemF a).1 ha).le]
  have hspFlt : ∀ a ∈ F, sp a < tstar := fun a ha => by
    have := (hmemF a).1 ha
    rw [hspF a ha] at this
    exact WithTop.coe_lt_coe.1 this
  have hspFc : ∀ a, a ∉ F → sp a = tstar := fun a ha => by
    have h1 : (tstar : WithTop ℝ) ≤ s a := not_lt.1 fun h' => ha ((hmemF a).2 h')
    have := hsp_coe a
    rw [min_eq_right h1] at this
    exact WithTop.coe_inj.1 this
  have hsp_le : ∀ a, sp a ≤ tstar := fun a => by
    have := (hsp_coe a).symm ▸ (min_le_right (s a) (tstar : WithTop ℝ))
    exact WithTop.coe_le_coe.1 this
  have hs_ge : ∀ a, ((sp a : ℝ) : WithTop ℝ) ≤ s a := fun a => (hsp_coe a).symm ▸ min_le_left _ _
  set La : ℝ := ∑ a ∈ F, sp a with hLa
  have hsp_all : (∑ a, sp a) = La + jj * tstar := by
    rw [← Finset.sum_add_sum_compl F sp,
      Finset.sum_congr rfl fun a ha => hspFc a (Finset.mem_compl.1 ha),
      Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]
  have hmap : (D.W.comp (Polynomial.X + Polynomial.C c)).map alg =
      ∏ a, (Polynomial.X - Polynomial.C (u a)) := by
    rw [Polynomial.map_comp, RC.th_spec, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, hu, map_sub]
    ring
  have hvieta : ∀ (v : Fin D.W.natDegree → RootClosure (MvPowerSeries (Fin (n + 1)) S.k)) (i : ℕ),
      i ≤ D.W.natDegree → (∏ a, (Polynomial.X - Polynomial.C (v a))).coeff i =
        (-1) ^ (D.W.natDegree - i) * ∑ T ∈ Finset.powersetCard (D.W.natDegree - i)
          (Finset.univ : Finset (Fin D.W.natDegree)), ∏ a ∈ T, v a := by
    intro v i hi
    have e1 : (∏ a, (Polynomial.X - Polynomial.C (v a))) =
        ((Finset.univ.val.map v).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Multiset.map_map]
      rfl
    rw [e1, Multiset.prod_X_sub_C_coeff _ (by simp [hi])]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [Finset.esymm_map_val]
  set Wc := D.W.comp (Polynomial.X + Polynomial.C c) with hWc
  have hcoef : ∀ i, i ≤ D.W.natDegree → alg (Wc.coeff i) =
      (-1) ^ (D.W.natDegree - i) * ∑ T ∈ Finset.powersetCard (D.W.natDegree - i)
        (Finset.univ : Finset (Fin D.W.natDegree)), ∏ a ∈ T, u a := by
    intro i hi
    rw [← Polynomial.coeff_map, hmap, hvieta u i hi]
  have hWcdeg : Wc.natDegree ≤ D.W.natDegree := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    nlinarith

  have hTsum : ∀ i, i ≤ D.W.natDegree → ∀ T ∈ Finset.powersetCard (D.W.natDegree - i)
      (Finset.univ : Finset (Fin D.W.natDegree)),
      La + jj * tstar ≤ (∑ a ∈ T, sp a) + i * tstar ∧
        (jj < i → La + jj * tstar < (∑ a ∈ T, sp a) + i * tstar) := by
    intro i hi T hT
    have hTc : T.card = D.W.natDegree - i := (Finset.mem_powersetCard.1 hT).2
    have hcc : (Tᶜ.card : ℝ) = i := by
      rw [Finset.card_compl, Fintype.card_fin, hTc]
      have : D.W.natDegree - (D.W.natDegree - i) = i := by omega
      rw [this]
    have hsplit : (∑ a, sp a) = (∑ a ∈ T, sp a) + ∑ a ∈ Tᶜ, sp a :=
      (Finset.sum_add_sum_compl T sp).symm
    have hle : ∑ a ∈ Tᶜ, sp a ≤ i * tstar := by
      rw [← hcc, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ => hsp_le a
    refine ⟨by linarith, fun hji => ?_⟩
    obtain ⟨b, hbT, hbF⟩ : ∃ b ∈ Tᶜ, b ∈ F := by
      by_contra hno
      push Not at hno
      have hsub : Tᶜ ⊆ Fᶜ := fun b hb => Finset.mem_compl.2 (hno b hb)
      have := Finset.card_le_card hsub
      rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hTc] at this
      omega
    have hlt : ∑ a ∈ Tᶜ, sp a < i * tstar := by
      rw [← hcc, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum (fun a _ => hsp_le a) ⟨b, hbT, hspFlt b hbF⟩
    linarith
  have hval : ∀ i, i ≤ D.W.natDegree →
      ((La + jj * tstar - i * tstar : ℝ) : WithTop ℝ) ≤
        centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff i) ∧
      (jj < i → ((La + jj * tstar - i * tstar : ℝ) : WithTop ℝ) <
        centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff i)) := by
    intro i hi
    rw [← RC.centreLemma_nuHat_algebraMap, hcoef i hi, RC.nuHat.map_mul, centreLemma_neg_one_pow,
      zero_add]
    have hprod : ∀ T ∈ Finset.powersetCard (D.W.natDegree - i)
        (Finset.univ : Finset (Fin D.W.natDegree)),
        (((∑ a ∈ T, sp a) : ℝ) : WithTop ℝ) ≤ RC.nuHat (∏ a ∈ T, u a) := by
      intro T _
      rw [centreLemma_map_prod, WithTop.coe_sum]
      exact Finset.sum_le_sum fun a _ => hs_ge a
    refine ⟨RC.nuHat.map_le_sum fun T hT => le_trans (WithTop.coe_le_coe.2 ?_) (hprod T hT),
      fun hji => RC.nuHat.map_lt_sum WithTop.coe_ne_top fun T hT =>
        lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) (hprod T hT)⟩
    · linarith [(hTsum i hi T hT).1]
    · linarith [(hTsum i hi T hT).2 hji]

  have hnuW : centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff jj) = ((La : ℝ) : WithTop ℝ) := by
    set PC := Finset.powersetCard m (Finset.univ : Finset (Fin D.W.natDegree)) with hPC
    have hFPC : F ∈ PC := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
    have hpi : RC.nuHat (∏ a ∈ F, u a) = ((La : ℝ) : WithTop ℝ) := by
      rw [centreLemma_map_prod, hLa, WithTop.coe_sum]
      exact Finset.sum_congr rfl hspF
    have hpiT : ∀ T ∈ PC, T ≠ F → ((La : ℝ) : WithTop ℝ) < RC.nuHat (∏ a ∈ T, u a) := by
      intro T hT' hne
      rw [centreLemma_map_prod]
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (centreLemma_sum_lt F T sp tstar hspFlt
        (fun i _ hi => (hspFc i hi).ge) (Finset.mem_powersetCard.1 hT').2 hne)) ?_
      rw [WithTop.coe_sum]
      exact Finset.sum_le_sum fun a _ => hs_ge a
    have hsigpi : ((La : ℝ) : WithTop ℝ) <
        RC.nuHat ((∑ T ∈ PC, ∏ a ∈ T, u a) - ∏ a ∈ F, u a) := by
      rw [← Finset.sum_erase_eq_sub hFPC]
      exact RC.nuHat.map_lt_sum WithTop.coe_ne_top fun T hT' =>
        hpiT T (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT')
    have e0 : D.W.natDegree - jj = m := by omega
    rw [← RC.centreLemma_nuHat_algebraMap, hcoef jj (by omega), e0, RC.nuHat.map_mul,
      centreLemma_neg_one_pow, zero_add]
    have e1 : (∑ T ∈ PC, ∏ a ∈ T, u a) = ∏ a ∈ F, u a + ((∑ T ∈ PC, ∏ a ∈ T, u a) - ∏ a ∈ F, u a) := by
      ring
    rw [e1, RC.nuHat.map_add_eq_of_lt_left (hpi ▸ hsigpi), hpi]

  set aW : ℝ := La + jj * tstar with haW
  have hgv : rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar Wc = (aW : WithTop ℝ) := by
    unfold rootGaussValue
    simp only [map_zero, add_zero, Polynomial.comp_X]
    have hjmem : jj ∈ Wc.support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0, AddValuation.map_zero] at hnuW
      exact WithTop.top_ne_coe hnuW
    apply le_antisymm
    · refine (Finset.inf_le hjmem).trans (le_of_eq ?_)
      rw [hnuW, ← WithTop.coe_add]
    · refine Finset.le_inf fun i hi => ?_
      have hi' : i ≤ D.W.natDegree := (Polynomial.le_natDegree_of_mem_supp i hi).trans hWcdeg
      have h1 := centreLemma_add_le_of_coe (b := i * tstar) (hval i hi').1
      rw [show La + jj * tstar - i * tstar + i * tstar = aW by ring] at h1
      exact h1

  set w := (P.vZ (P.zPrime ep0)).w with hw
  have hfin : ∀ i : ℕ, (Function.support fun β : Fin (n + 1) →₀ ℕ =>
      if exponentWeight w β + i * tstar = aW then coeff β (φ (Wc.coeff i)) else (0 : S.k)).Finite := by
    intro i
    refine (centreLemma_finite_weight_le w hwpos (aW - i * tstar)).subset fun β hβ => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hβ
    obtain ⟨h1, -⟩ := hβ
    show exponentWeight w β ≤ aW - i * tstar
    linarith
  set fc : ℕ → MvPolynomial (Fin (n + 1)) S.k := fun i => ∑ β ∈ (hfin i).toFinset,
    MvPolynomial.monomial β (if exponentWeight w β + i * tstar = aW then coeff β (φ (Wc.coeff i))
      else (0 : S.k)) with hfc
  have hfc_coeff : ∀ i β, MvPolynomial.coeff β (fc i) =
      if exponentWeight w β + i * tstar = aW then coeff β (φ (Wc.coeff i)) else 0 := by
    intro i β
    rw [hfc, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h1 : β ∈ (hfin i).toFinset
    · rw [if_pos h1]
    · rw [if_neg h1]
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h1
      exact h1.symm
  set Fp : Polynomial (MvPolynomial (Fin (n + 1)) S.k) :=
    ∑ i ∈ Finset.range (D.W.natDegree + 1), Polynomial.monomial i (fc i) with hFp
  have hFp_coeff : ∀ i, Fp.coeff i = if i ≤ D.W.natDegree then fc i else 0 := by
    intro i
    rw [hFp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hFpc : ∀ i β, MvPolynomial.coeff β (Fp.coeff i) =
      if exponentWeight w β + i * tstar = aW then coeff β (φ (Wc.coeff i)) else 0 := by
    intro i β
    by_cases hi : i ≤ D.W.natDegree
    · rw [hFp_coeff, if_pos hi, hfc_coeff]
    · rw [hFp_coeff, if_neg hi, MvPolynomial.coeff_zero_apply,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Wc.natDegree < i), map_zero, map_zero,
        ite_self]
  have hFpmap : Fp.map MvPolynomial.coeToMvPowerSeries.ringHom =
      tauDerivation_weightPart w tstar aW (Wc.map φ.toRingHom) := by
    refine Polynomial.ext fun i => MvPowerSeries.ext fun β => ?_
    rw [Polynomial.coeff_map, centreLemma_weightPart_coeff, Polynomial.coeff_map]
    show MvPowerSeries.coeff β ((Fp.coeff i : MvPolynomial (Fin (n + 1)) S.k) :
      MvPowerSeries (Fin (n + 1)) S.k) = _
    rw [MvPolynomial.coeff_coe, hFpc]
    rfl
  have hFp_high : ∀ i, jj < i → Fp.coeff i = 0 := by
    intro i hi
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [hFpc, MvPolynomial.coeff_zero_apply]
    split_ifs with hw'
    · by_contra hne
      by_cases hir : i ≤ D.W.natDegree
      · have h1 := centreLemma_le_weight (P.vZ (P.zPrime ep0)) hφ hne
        have h2 := (hval i hir).2 hi
        rw [show exponentWeight (P.vZ (P.zPrime ep0)).w β = La + jj * tstar - i * tstar by
          rw [← hw]; linarith] at h1
        exact absurd (h2.trans_le h1) (lt_irrefl _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Wc.natDegree < i), map_zero,
          map_zero] at hne
        exact hne rfl
    · rfl
  have hWj0 : Wc.coeff jj ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hnuW
    exact WithTop.top_ne_coe hnuW
  obtain ⟨βj, hβj, hwβj⟩ := centreLemma_exists_eq_weight (P.vZ (P.zPrime ep0)) hφ hWj0
  have hFp_jj : Fp.coeff jj ≠ 0 := by
    intro h0
    have h1 := hFpc jj βj
    rw [h0, MvPolynomial.coeff_zero_apply, if_pos] at h1
    · exact hβj h1.symm
    · rw [hnuW] at hwβj
      have := WithTop.coe_inj.1 hwβj
      rw [← hw] at this
      linarith
  have hFpdeg : Fp.natDegree = jj :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => hFp_high i (by exact_mod_cast hi))
      hFp_jj
  have hFp0 : Fp ≠ 0 := fun h0 => hFp_jj (by rw [h0, Polynomial.coeff_zero])

  have hint : IsIntegral (MvPowerSeries (Fin (n + 1)) S.k) (RC.th a0 - alg c) := by
    have h1 : IsIntegral (MvPowerSeries (Fin (n + 1)) S.k) (RC.th a0) := by
      refine ⟨D.W, D.isWeierstrass.1, ?_⟩
      rw [← Polynomial.eval_map, RC.th_spec, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a0) (by simp)
    exact h1.sub isIntegral_algebraMap
  obtain ⟨Ga, iR, iD, ev, hevinj, hevspec⟩ := tauDerivation_exists_ev (P.vZ (P.zPrime ep0)) hwpos φ
    hφ RC.nuHat RC.centreLemma_nuHat_algebraMap (RC.th a0 - alg c) hint tstar htpos hbest

  have hph : ev Polynomial.X ≠ 0 := by
    have hA : (tstar : WithTop ℝ) ≤ rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar
        (Polynomial.X : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) := by
      unfold rootGaussValue
      simp only [map_zero, add_zero, Polynomial.comp_X]
      refine Finset.le_inf fun i hi => ?_
      rw [Polynomial.support_X] at hi
      rw [Finset.mem_singleton] at hi
      subst hi
      rw [Polynomial.coeff_X_one, AddValuation.map_one, zero_add, Nat.cast_one, one_mul]
    have hB : (Polynomial.X : Polynomial (MvPolynomial (Fin (n + 1)) S.k)).map
        MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart w tstar tstar ((Polynomial.X : Polynomial
          (MvPowerSeries (Fin (n + 1)) S.k)).map φ.toRingHom) := by
      refine Polynomial.ext fun i => MvPowerSeries.ext fun β => ?_
      rw [Polynomial.coeff_map, centreLemma_weightPart_coeff, Polynomial.coeff_map]
      by_cases hi : i = 1
      · subst hi
        rw [Polynomial.coeff_X_one, Polynomial.coeff_X_one, RingHom.map_one, RingHom.map_one]
        by_cases hβ : β = 0
        · subst hβ
          rw [if_pos (by rw [exponentWeight_zero]; push_cast; ring)]
        · rw [MvPowerSeries.coeff_one, if_neg hβ]
          split_ifs <;> rfl
      · rw [Polynomial.coeff_X_of_ne_one hi, Polynomial.coeff_X_of_ne_one hi]
        simp
    obtain ⟨-, hiff⟩ := hevspec Polynomial.X tstar Polynomial.X hA hB
    exact hiff.1 (by rw [Polynomial.aeval_X]; exact hbest)

  have hKr : RC.Kl.card ≤ D.W.natDegree := by simpa using Finset.card_le_univ RC.Kl
  have hsa0 : s a0 = (tstar : WithTop ℝ) := hbest
  have hroot : ∀ i < RC.Kl.card,
      (Polynomial.hasseDeriv i Fp).eval₂ (ev.comp Polynomial.C) (ev Polynomial.X) = 0 := by
    intro i hi
    rw [← centreLemma_ringHom_eq_eval₂]
    have hi' : i ≤ D.W.natDegree := by omega
    have hA : ((aW - i * tstar : ℝ) : WithTop ℝ) ≤
        rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar (Polynomial.hasseDeriv i Wc) := by
      unfold rootGaussValue
      simp only [map_zero, add_zero, Polynomial.comp_X]
      refine Finset.le_inf fun j _ => ?_
      rw [Polynomial.hasseDeriv_coeff, AddValuation.map_mul]
      have h1 := centreLemma_coe_le_of_add
        (centreLemma_le_of_rootGaussValue _ _ _ _ hgv (j + i))
      have h2 := centreLemma_add_le_of_coe (b := j * tstar) h1
      have h3 : (0 : WithTop ℝ) ≤ centreValuation (P.vZ (P.zPrime ep0))
          ((((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k)) := by
        rw [centreValuation_apply]
        exact centreLemma_toWithTop_nonneg _
      have h4 : centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff (j + i)) + ((j * tstar : ℝ) : WithTop ℝ) ≤
          centreValuation (P.vZ (P.zPrime ep0)) ((((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k)) +
            centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff (j + i)) + ((j * tstar : ℝ) : WithTop ℝ) :=
        add_le_add (le_add_of_nonneg_left h3) le_rfl
      refine le_trans (le_of_eq ?_) (h2.trans h4)
      congr 1
      push_cast
      ring
    have hB : (Polynomial.hasseDeriv i Fp).map MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart w tstar (aW - i * tstar)
          ((Polynomial.hasseDeriv i Wc).map φ.toRingHom) := by
      refine Polynomial.ext fun j => MvPowerSeries.ext fun β => ?_
      rw [Polynomial.coeff_map, centreLemma_weightPart_coeff, Polynomial.coeff_map,
        Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff]
      have e1 : MvPolynomial.coeToMvPowerSeries.ringHom
          ((((j + i).choose i : ℕ) : MvPolynomial (Fin (n + 1)) S.k) * Fp.coeff (j + i)) =
          (((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k) *
            ((Fp.coeff (j + i) : MvPolynomial (Fin (n + 1)) S.k) : MvPowerSeries (Fin (n + 1)) S.k) := by
        rw [RingHom.map_mul, map_natCast]
        rfl
      have e2 : φ.toRingHom ((((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k) *
          Wc.coeff (j + i)) = (((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k) *
            φ (Wc.coeff (j + i)) := by
        rw [RingHom.map_mul, map_natCast]
        rfl
      have e3 : ∀ g : MvPowerSeries (Fin (n + 1)) S.k,
          MvPowerSeries.coeff β ((((j + i).choose i : ℕ) : MvPowerSeries (Fin (n + 1)) S.k) * g) =
            ((j + i).choose i) • MvPowerSeries.coeff β g := fun g => by
        rw [← nsmul_eq_mul, map_nsmul]
      rw [e1, e2, e3, e3, MvPolynomial.coeff_coe, hFpc]
      have hcond : (exponentWeight w β + ((j + i : ℕ) : ℝ) * tstar = aW) ↔
          (exponentWeight w β + (j : ℝ) * tstar = aW - i * tstar) := by
        push_cast
        constructor <;> intro h' <;> linarith
      by_cases hc : exponentWeight w β + (j : ℝ) * tstar = aW - i * tstar
      · rw [if_pos (hcond.2 hc), if_pos hc]
      · rw [if_neg (mt hcond.1 hc), if_neg hc, smul_zero]
    have hC : ((aW - i * tstar : ℝ) : WithTop ℝ) <
        RC.nuHat (Polynomial.aeval (RC.th a0 - alg c) (Polynomial.hasseDeriv i Wc)) := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, centreLemma_hasseDeriv_map,
        ← Polynomial.taylor_coeff, Polynomial.taylor_apply, hmap, Polynomial.prod_comp]
      have e1 : ∀ a, (Polynomial.X - Polynomial.C (u a)).comp
          (Polynomial.X + Polynomial.C (RC.th a0 - alg c)) =
          Polynomial.X - Polynomial.C (u a - (RC.th a0 - alg c)) := fun a => by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        ring
      simp only [e1]
      rw [hvieta (fun a => u a - (RC.th a0 - alg c)) i hi', RC.nuHat.map_mul,
        centreLemma_neg_one_pow, zero_add]
      refine RC.nuHat.map_lt_sum WithTop.coe_ne_top fun T hT => ?_
      by_cases ha0T : a0 ∈ T
      · rw [Finset.prod_eq_zero ha0T (by simp [hu]), AddValuation.map_zero]
        exact WithTop.coe_lt_top _
      · have hTc : T.card = D.W.natDegree - i := (Finset.mem_powersetCard.1 hT).2
        obtain ⟨b, hbT, hbK⟩ : ∃ b ∈ T, b ∈ RC.Kl := by
          by_contra hno
          push Not at hno
          have hsub : RC.Kl ⊆ Tᶜ := fun b hb => Finset.mem_compl.2 fun hbT => hno b hbT hb
          have := Finset.card_le_card hsub
          rw [Finset.card_compl, Fintype.card_fin, hTc] at this
          omega
        have hge : ∀ a, ((sp a : ℝ) : WithTop ℝ) ≤ RC.nuHat (u a - (RC.th a0 - alg c)) := by
          intro a
          rw [hsp_coe a]
          have h1 := RC.nuHat.map_sub (u a) (u a0)
          refine le_trans (le_of_eq ?_) h1
          show min (s a) (tstar : WithTop ℝ) = min (s a) (s a0)
          rw [hsa0]
        have hgt : ((sp b : ℝ) : WithTop ℝ) < RC.nuHat (u b - (RC.th a0 - alg c)) := by
          have h1 : u b - (RC.th a0 - alg c) = RC.th b - RC.th a0 := by simp [hu]
          rw [h1]
          refine lt_of_lt_of_le ?_ (RC.Kl_close b hbK a0 ha0)
          exact WithTop.coe_lt_coe.2 (lt_of_le_of_lt (hsp_le b) (lt_of_le_of_lt htR hRplus))
        rw [centreLemma_map_prod, ← Finset.add_sum_erase T _ hbT]
        have hsum1 : ((aW - i * tstar : ℝ) : WithTop ℝ) ≤
            ((sp b : ℝ) : WithTop ℝ) + ((∑ a ∈ T.erase b, sp a : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add, WithTop.coe_le_coe, Finset.add_sum_erase T sp hbT]
          linarith [(hTsum i hi' T hT).1]
        refine lt_of_le_of_lt hsum1 (WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hgt ?_)
        rw [WithTop.coe_sum]
        exact Finset.sum_le_sum fun a _ => hge a
    obtain ⟨-, hiff⟩ := hevspec (Polynomial.hasseDeriv i Wc) (aW - i * tstar)
      (Polynomial.hasseDeriv i Fp) hA hB
    by_contra hne
    exact (ne_of_gt hC) (hiff.2 hne)

  have hKpos : 0 < RC.Kl.card := Finset.card_pos.2 ⟨a0, ha0⟩
  have hdeg2 : Fp.natDegree < 2 * RC.Kl.card := by
    rw [hFpdeg]
    have h1 : (D.W.natDegree : ℝ) < 2 * RC.Kl.card := by
      have : (1 : ℝ) ≤ RC.Kl.card := by exact_mod_cast hKpos
      linarith
    have h2 : D.W.natDegree < 2 * RC.Kl.card := by exact_mod_cast h1
    omega
  obtain ⟨A, B, e, kk, Ps, hB0, hA0, hrel, hFeq, hPh, hPs, hkmin, hkdeg, hnp⟩ :=
    initialFactor_exists_purelyInseparable p (ev.comp Polynomial.C) hevinj (ev Polynomial.X) hph
      Fp hFp0 RC.Kl.card hroot hdeg2
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hkk : 1 ≤ kk := by
    by_contra h0
    push Not at h0
    have : kk = 0 := by omega
    rw [this, zero_mul] at hkmin
    omega
  set Φ := Polynomial.C B * Polynomial.X ^ (p ^ e) - Polynomial.C A with hΦ
  have hFpGH : Fp = Φ * (Φ ^ (kk - 1) * Ps) := by
    rw [hFeq, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  have hom : ∀ i, ∀ β ∈ ((Φ * (Φ ^ (kk - 1) * Ps)).coeff i).support,
      exponentWeight w β + i * tstar = aW := by
    rw [← hFpGH]
    intro i β hβ
    rw [MvPolynomial.mem_support_iff, hFpc] at hβ
    by_contra hne
    rw [if_neg hne] at hβ
    exact hβ rfl
  obtain ⟨d1, hd1⟩ := initialFactor_isHomogeneous_of_mul w tstar aW Φ (Φ ^ (kk - 1) * Ps)
    (hFpGH ▸ hFp0) hom
  have hΦq : Φ.coeff (p ^ e) = B := by
    rw [hΦ, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_C,
      if_neg hq0, sub_zero]
  have hΦ0 : Φ.coeff 0 = -A := by
    rw [hΦ, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hq0),
      Polynomial.coeff_C, if_pos rfl, zero_sub]
  refine ⟨⟨Ga, ev, hevinj, hevspec, aW, hgv, A, B, e, kk, Ps, d1 - (p : ℝ) ^ e * tstar, hB0, hA0,
    hrel, ?_, ?_, ?_, ?_, ?_, ?_, hkmin, ?_, hnp⟩⟩
  · intro β hβ
    have h1 := hd1 (p ^ e) β (by rw [hΦq]; exact hβ)
    push_cast at h1
    linarith
  · intro β hβ
    have h1 := hd1 0 β (by rw [hΦ0, MvPolynomial.support_neg]; exact hβ)
    push_cast at h1
    linarith
  · rw [← hFeq]
    exact hFpdeg
  · rw [← hFeq]
    exact hFpmap
  · rw [centreLemma_ringHom_eq_eval₂]
    exact hPh
  · rw [centreLemma_ringHom_eq_eval₂]
    exact hPs
  · exact hkdeg.trans (hFpdeg ▸ Nat.sub_le _ _)

theorem RootCluster.false_of_e_eq_zero (h : HypZ P sc pr ep0) (RC : RootCluster D)
    (a0 : Fin D.W.natDegree) (ha0 : a0 ∈ RC.Kl) (c : MvPowerSeries (Fin (n + 1)) S.k)
    (tstar : ℝ) (hc : constantCoeff c = 0)
    (hbest : RC.nuHat (RC.th a0 - algebraMap _ _ c) = tstar)
    (hmax : ∀ c' : MvPowerSeries (Fin (n + 1)) S.k, constantCoeff c' = 0 →
      RC.nuHat (RC.th a0 - algebraMap _ _ c') ≤ (tstar : WithTop ℝ))
    (htR : tstar ≤ S.maxWeight)
    (hnu : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) <
      centreValuation (P.vZ (P.zPrime ep0)) c)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (hφ : ∀ i, φ (P.Xp i) = X i)
    (hlow : ∃ β : Fin (n + 1) →₀ ℕ,
      coeff β (φ ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff
        (D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card))) ≠ 0 ∧
      centreValuation (P.vZ (P.zPrime ep0)) ((D.W.comp (Polynomial.X + Polynomial.C c)).coeff
        (D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card)) =
        ((exponentWeight (fun i => P.b i + (P.zPrime ep0 : ℝ)) β : ℝ) : WithTop ℝ) ∧
      (β.degree : ℝ) < 2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ))
    (IF : RC.InitialFactorisation a0 c tstar φ) (he : IF.e = 0) : False := by
  classical
  obtain ⟨-, hZX, -, -, hX, ht1pos, -, -⟩ := h.numbers
  obtain ⟨-, hK88, -⟩ := RC.card_bounds h
  have hth : ((S.maxWeight - 100 * sc.Xs : ℝ) : WithTop ℝ) < RC.nuHat (RC.th a0) := by
    have := RC.Kl_sub ha0
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have htpos : 0 < tstar := by
    have := hmax 0 (map_zero _)
    simp only [map_zero, sub_zero] at this
    have := WithTop.coe_lt_coe.1 (hth.trans_le this)
    linarith
  have hwpos : ∀ i, 0 < (P.vZ (P.zPrime ep0)).w i := fun i => by
    show 0 < P.b i + (P.zPrime ep0 : ℝ)
    linarith [P.b_pos i, (P.zPrime ep0).2]
  have hZpos : (0 : ℝ) < (P.zPrime ep0 : ℝ) := by
    rw [zPrime, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hFpdeg := IF.natDegree_initial
  have hFpmap := IF.initial_eq
  set jj := D.W.natDegree - (rootsBelow RC.nuHat RC.th (algebraMap _ _ c) tstar).card with hjj
  set Wc := D.W.comp (Polynomial.X + Polynomial.C c) with hWc
  set Fp := (Polynomial.C IF.B1 * Polynomial.X ^ (p ^ IF.e) - Polynomial.C IF.A1) ^ IF.kk * IF.Ps
    with hFp
  have hKpos : 0 < RC.Kl.card := Finset.card_pos.2 ⟨a0, ha0⟩
  have hKkk : RC.Kl.card ≤ IF.kk := by
    have := IF.card_le
    rwa [he, pow_zero, mul_one] at this
  have hKj : RC.Kl.card ≤ jj := by
    have := IF.le_natDegree
    have h2 := (RC.farSum_lt h a0 ha0 c tstar hc hbest hmax htR hnu).1
    exact h2
  have hFp0 : Fp ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hFpdeg
    omega
  have hΦ : Polynomial.C IF.B1 * Polynomial.X ^ (p ^ IF.e) - Polynomial.C IF.A1 =
      Polynomial.C IF.B1 * Polynomial.X + Polynomial.C (-IF.A1) := by
    rw [he, pow_zero, pow_one, Polynomial.C_neg, sub_eq_add_neg]
  have hlc : Fp.coeff jj = IF.B1 ^ IF.kk * IF.Ps.leadingCoeff := by
    rw [← hFpdeg, ← Polynomial.leadingCoeff, hFp, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_pow, hΦ, Polynomial.leadingCoeff_linear IF.B1_ne_zero]
  have hcoefF : ∀ β', MvPolynomial.coeff β' (Fp.coeff jj) =
      if exponentWeight (P.vZ (P.zPrime ep0)).w β' + jj * tstar = IF.aW then
        coeff β' (φ (Wc.coeff jj)) else 0 := by
    intro β'
    have := congrArg (fun Q => MvPowerSeries.coeff β' (Q.coeff jj)) hFpmap
    simp only [Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeff_coe] at this
    rw [this, centreLemma_weightPart_coeff, Polynomial.coeff_map]
    rfl
  have hgauss := centreLemma_le_of_rootGaussValue _ _ _ _ IF.rootGaussValue_eq jj
  obtain ⟨β, hβ1, hβ2, hβ3⟩ := hlow

  have hlcne : Fp.coeff jj ≠ 0 := by
    rw [← hFpdeg]
    exact Polynomial.leadingCoeff_ne_zero.2 hFp0
  obtain ⟨β', hβ'⟩ : ∃ β', MvPolynomial.coeff β' (Fp.coeff jj) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hlcne (MvPolynomial.ext _ _ fun b => by rw [hno b, MvPolynomial.coeff_zero_apply])
  rw [hcoefF] at hβ'
  have hw' : exponentWeight (P.vZ (P.zPrime ep0)).w β' + jj * tstar = IF.aW := by
    by_contra hne
    rw [if_neg hne] at hβ'
    exact hβ' rfl
  rw [if_pos hw'] at hβ'
  have hle' := centreLemma_le_weight (P.vZ (P.zPrime ep0)) hφ hβ'
  have hwβ : exponentWeight (P.vZ (P.zPrime ep0)).w β + jj * tstar = IF.aW := by
    have h3 : centreValuation (P.vZ (P.zPrime ep0)) (Wc.coeff jj) =
        ((IF.aW - jj * tstar : ℝ) : WithTop ℝ) := by
      apply le_antisymm
      · rw [show IF.aW - jj * tstar = exponentWeight (P.vZ (P.zPrime ep0)).w β' by linarith]
        exact hle'
      · have key : ∀ x : WithTop ℝ, (IF.aW : WithTop ℝ) ≤ x + ((jj * tstar : ℝ) : WithTop ℝ) →
            ((IF.aW - jj * tstar : ℝ) : WithTop ℝ) ≤ x := by
          intro x hx
          induction x with
          | top => exact le_top
          | coe x =>
            rw [← WithTop.coe_add, WithTop.coe_le_coe] at hx
            exact WithTop.coe_le_coe.2 (by linarith)
        exact key _ hgauss
    have h5 := hβ2
    rw [h3] at h5
    have h6 : exponentWeight (P.vZ (P.zPrime ep0)).w β = IF.aW - jj * tstar :=
      (WithTop.coe_inj.1 h5).symm
    linarith
  have hβF : MvPolynomial.coeff β (Fp.coeff jj) ≠ 0 := by
    rw [hcoefF, if_pos hwβ]
    exact hβ1
  rw [hlc] at hβF
  have hβsupp : β ∈ (IF.B1 ^ IF.kk * IF.Ps.leadingCoeff).support :=
    MvPolynomial.mem_support_iff.2 hβF
  by_cases hB : ∀ β' ∈ IF.B1.support, β' = 0
  ·
    have hB1C : IF.B1 = MvPolynomial.C (MvPolynomial.coeff 0 IF.B1) := by
      ext b'
      rw [MvPolynomial.coeff_C]
      by_cases h0 : b' = 0
      · subst h0
        simp
      · rw [if_neg (Ne.symm h0)]
        by_contra hne
        exact h0 (hB b' (MvPolynomial.mem_support_iff.2 hne))
    set b := MvPolynomial.coeff 0 IF.B1 with hbdef
    have hb0 : b ≠ 0 := fun h0 => IF.B1_ne_zero (by rw [hB1C, h0, map_zero])
    have hwB : IF.wB = 0 := by
      have := IF.homogeneous_B1 0 (MvPolynomial.mem_support_iff.2 hb0)
      rw [exponentWeight_zero] at this
      linarith
    set f := MvPolynomial.C b⁻¹ * IF.A1 with hfdef
    have hfhom : ∀ b' ∈ f.support, exponentWeight (P.vZ (P.zPrime ep0)).w b' = tstar := by
      intro b' hb'
      have h1 : b' ∈ IF.A1.support := by
        rw [MvPolynomial.mem_support_iff] at hb' ⊢
        rw [hfdef, MvPolynomial.coeff_C_mul] at hb'
        exact right_ne_zero_of_mul hb'
      have := IF.homogeneous_A1 b' h1
      rw [he, pow_zero, one_mul, hwB, zero_add] at this
      exact this
    set gg : MvPowerSeries (Fin (n + 1)) S.k := φ.symm (f : MvPowerSeries (Fin (n + 1)) S.k)
      with hggdef
    have hφgg : φ gg = (f : MvPowerSeries (Fin (n + 1)) S.k) := φ.apply_symm_apply _
    have hcc0 : constantCoeff (f : MvPowerSeries (Fin (n + 1)) S.k) = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
      by_contra hne
      have := hfhom 0 (MvPolynomial.mem_support_iff.2 hne)
      rw [exponentWeight_zero] at this
      linarith
    have hgg0 : constantCoeff gg = 0 := centreLemma_constantCoeff_symm φ hcc0
    have hggv : (tstar : WithTop ℝ) ≤ centreValuation (P.vZ (P.zPrime ep0)) gg := by
      refine (centreLemma_le_iff _ hφ _ _).2 fun b' hb' => ?_
      rw [hφgg, MvPolynomial.coeff_coe] at hb'
      exact (hfhom b' (MvPolynomial.mem_support_iff.2 hb')).ge
    have hPl1 : (tstar : WithTop ℝ) ≤ rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 tstar
        (Polynomial.X - Polynomial.C gg) := by
      unfold rootGaussValue
      simp only [map_zero, add_zero, Polynomial.comp_X]
      refine Finset.le_inf fun i hi => ?_
      rcases i with _ | _ | i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
          AddValuation.map_neg, CharP.cast_eq_zero, zero_mul, WithTop.coe_zero, add_zero]
        exact hggv
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
          one_ne_zero, if_false, sub_zero, AddValuation.map_one, zero_add, Nat.cast_one, one_mul,
          zero_add]
        exact le_rfl
      · exfalso
        rw [Polynomial.mem_support_iff] at hi
        apply hi
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega),
          if_neg (by omega), sub_zero]
    have hφapp : ∀ x, φ.toRingHom x = φ x := fun x => rfl
    have hPl2 : (Polynomial.X - Polynomial.C f).map MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart (P.vZ (P.zPrime ep0)).w tstar tstar
          ((Polynomial.X - Polynomial.C gg).map φ.toRingHom) := by
      refine Polynomial.ext fun i => MvPowerSeries.ext fun b' => ?_
      rw [centreLemma_weightPart_coeff, Polynomial.coeff_map, Polynomial.coeff_map]
      rcases i with _ | _ | i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
          map_neg, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hφapp, hφgg, CharP.cast_eq_zero,
          zero_mul, add_zero, MvPolynomial.coeff_coe]
        split_ifs with hw
        · rfl
        · by_contra hne
          have hne' : MvPolynomial.coeff b' f ≠ 0 := by
            intro h0
            apply hne
            rw [h0, neg_zero]
          exact hw (hfhom b' (MvPolynomial.mem_support_iff.2 hne'))
      · simp only [zero_add, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
          one_ne_zero, if_false, sub_zero, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          Nat.cast_one, one_mul, hφapp, MvPolynomial.coe_one]
        split_ifs with hw
        · rfl
        · rw [MvPowerSeries.coeff_one, if_neg]
          intro h0
          subst h0
          rw [exponentWeight_zero, zero_add] at hw
          exact hw rfl
      · simp [Polynomial.coeff_X, Polynomial.coeff_C]
    obtain ⟨hge, hiff⟩ := IF.ev_spec (Polynomial.X - Polynomial.C gg) tstar
      (Polynomial.X - Polynomial.C f) hPl1 hPl2
    have hev : IF.ev (Polynomial.X - Polynomial.C f) = 0 := by
      have hΦ' : Polynomial.C IF.B1 * Polynomial.X ^ (p ^ IF.e) - Polynomial.C IF.A1 =
          Polynomial.C (MvPolynomial.C b) * (Polynomial.X - Polynomial.C f) := by
        rw [he, pow_zero, pow_one, hB1C, mul_sub, ← Polynomial.C_mul, hfdef, ← mul_assoc,
          ← MvPolynomial.C_mul, mul_inv_cancel₀ hb0, MvPolynomial.C_1, one_mul]
      have h1 := IF.ev_Ph
      rw [hΦ', map_mul] at h1
      refine (mul_eq_zero.1 h1).resolve_left fun h0 => hb0 ?_
      have h2 : (IF.ev.comp Polynomial.C) (MvPolynomial.C b) = (IF.ev.comp Polynomial.C) 0 := by
        rw [RingHom.comp_apply, h0, RingHom.comp_apply, map_zero, map_zero]
      have h3 := IF.ev_injective h2
      rw [← MvPolynomial.C_0] at h3
      exact MvPolynomial.C_injective _ _ h3
    have hgt : (tstar : WithTop ℝ) <
        RC.nuHat (Polynomial.aeval (RC.th a0 - algebraMap _ _ c) (Polynomial.X - Polynomial.C gg)) :=
      lt_of_le_of_ne hge fun h' => (hiff.1 h'.symm) hev
    have e1 : Polynomial.aeval (RC.th a0 - algebraMap _ _ c) (Polynomial.X - Polynomial.C gg) =
        RC.th a0 - algebraMap (MvPowerSeries (Fin (n + 1)) S.k) _ (c + gg) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_add]
      ring
    rw [e1] at hgt
    have := hmax (c + gg) (by rw [map_add, hc, hgg0, add_zero])
    exact absurd (hgt.trans_le this) (lt_irrefl _)
  ·
    push Not at hB
    obtain ⟨β1, hβ1m, hβ1ne⟩ := hB
    have hwB : 0 < IF.wB := by
      rw [← IF.homogeneous_B1 β1 hβ1m]
      exact centreLemma_weight_pos _ hwpos hβ1ne
    have hdeg1 : ∀ b' ∈ IF.B1.support, 1 ≤ b'.degree := by
      intro b' hb'
      by_contra hlt
      push Not at hlt
      have h0 : b' = 0 := (Finsupp.degree_eq_zero_iff b').1 (by omega)
      have := IF.homogeneous_B1 b' hb'
      rw [h0, exponentWeight_zero] at this
      linarith
    have hdegβ : IF.kk + 0 ≤ β.degree :=
      centreLemma_polyDegree_mul _ _ IF.kk 0 (centreLemma_polyDegree_pow _ hdeg1 IF.kk)
        (fun _ _ => Nat.zero_le _) β hβsupp
    have hJ : (0 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := Nat.cast_nonneg _
    have ho : 2 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs / (P.zPrime ep0 : ℝ) ≤
        2 * ((D.N * D.j0 : ℕ) : ℝ) / 900 := by
      have hZeq : (P.zPrime ep0 : ℝ) = (P.Z0 : ℝ) - ep0 := by
        rw [zPrime, Real.coe_toNNReal _ (by linarith)]
      rw [div_le_div_iff₀ hZpos (by norm_num), hZeq]
      nlinarith [mul_le_mul_of_nonneg_left hZX (by positivity : (0 : ℝ) ≤ 2 * ((D.N * D.j0 : ℕ) : ℝ))]
    have hK : ((RC.Kl.card : ℕ) : ℝ) ≤ (β.degree : ℝ) := by
      exact_mod_cast le_trans hKkk (by omega)
    have h7 : (β.degree : ℝ) < 2 * ((D.N * D.j0 : ℕ) : ℝ) / 900 := lt_of_lt_of_le hβ3 ho
    linarith [h7, hK, hK88, hJ]

end ProjectedData

end LimitLemma

end LargeCharacteristic
