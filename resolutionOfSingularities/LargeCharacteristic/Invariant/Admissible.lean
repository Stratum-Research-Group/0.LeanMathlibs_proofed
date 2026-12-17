import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.RealValuation

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

variable {σ k ι : Type*} [Fintype σ] [Field k] (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem admissible_valuation_prod_ge {K : Type*} [Field K] (ν : RealValuation K)
    (t : Multiset K) (ht : ∀ x ∈ t, (1 : WithTop ℝ) ≤ ν x) :
    ((Multiset.card t : ℕ) : WithTop ℝ) ≤ ν t.prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, ν.map_mul, Nat.cast_succ, add_comm]
    exact add_le_add (ht a (Multiset.mem_cons_self a t))
      (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx))

private theorem admissible_valuation_sum_ge {K : Type*} [Field K] (ν : RealValuation K)
    (t : Multiset K) (g : WithTop ℝ) (ht : ∀ x ∈ t, g ≤ ν x) : g ≤ ν t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact ν.map_le_add (ht a (Multiset.mem_cons_self a t))
      (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx))

private theorem admissible_valuation_esymm_ge {K : Type*} [Field K] (ν : RealValuation K)
    (t : Multiset K) (ht : ∀ x ∈ t, (1 : WithTop ℝ) ≤ ν x) (l : ℕ) :
    ((l : ℕ) : WithTop ℝ) ≤ ν (t.esymm l) := by
  unfold Multiset.esymm
  refine admissible_valuation_sum_ge ν _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at hu
  rw [← hu.2]
  exact admissible_valuation_prod_ge ν u fun y hy => ht y (Multiset.mem_of_le hu.1 hy)

private theorem admissible_valuation_term_gt {K : Type*} [Field K] (ν : RealValuation K)
    {x a : K} {γ : ℝ} (hx : ν x = γ) (hγ : γ < 1) (j n : ℕ) (hn : 1 ≤ n)
    (ha : ((n : ℝ) : WithTop ℝ) ≤ ν a) :
    ((((j + n : ℕ) : ℝ) * γ : ℝ) : WithTop ℝ) < ν (a * x ^ j) := by
  rw [ν.map_mul, ν.map_pow, hx]
  rcases eq_or_ne (ν a) ⊤ with h | h
  · rw [h, top_add]
    exact WithTop.coe_lt_top _
  · obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hβ] at ha ⊢
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_lt_coe]
    have hβ' : (n : ℝ) ≤ β := WithTop.coe_le_coe.1 ha
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [nsmul_eq_mul]
    push_cast
    nlinarith

theorem admissible_iff_roots (c : ι → MvPowerSeries σ k) (v : Centre σ k) (hw : ∀ s, v.w s ≤ 1)
    (ν : RealValuation (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))
    (hν : ∀ (g : MvPowerSeries σ k) (a : ℝ), 0 ≤ a →
      (g ∈ v.ideal a ↔ (a : WithTop ℝ) ≤
        ν (algebraMap (MvPowerSeries σ k) (AlgebraicClosure (FractionRing (MvPowerSeries σ k))) g))) :
    F.Admissible c v ↔ ∀ i, ∀ θ ∈ ((F.f i).map (algebraMap (MvPowerSeries σ k)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))).roots,
      (1 : WithTop ℝ) ≤ ν (θ - algebraMap (MvPowerSeries σ k)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ k))) (c i)) := by
  set φ := algebraMap (MvPowerSeries σ k) (AlgebraicClosure (FractionRing (MvPowerSeries σ k)))
    with hφ
  have hQdeg : ∀ i, (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).natDegree = F.deg := fun i => by
    rw [Polynomial.natDegree_taylor, (F.monic i).natDegree_map φ, F.natDegree_eq i]
  have hQmonic : ∀ i, (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).Monic := fun i => by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]
    exact (F.monic i).map φ
  have hcoeff : ∀ i n, (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).coeff n =
      φ ((Polynomial.taylor (c i) (F.f i)).coeff n) := fun i n => by
    rw [← Polynomial.map_taylor, Polynomial.coeff_map]
  constructor
  · rintro h i θ hθ
    have hroot : ((F.f i).map φ).eval θ = 0 :=
      (Polynomial.mem_roots ((F.monic i).map φ).ne_zero).1 hθ
    have hev : (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).eval (θ - φ (c i)) = 0 := by
      rw [Polynomial.taylor_eval, sub_add_cancel]
      exact hroot
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hγ1 : γ < 1 := by
      rw [← hγ] at hlt
      exact_mod_cast hlt
    have hlead : (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).coeff F.deg = 1 := by
      have := (hQmonic i).coeff_natDegree
      rwa [hQdeg i] at this
    rw [Polynomial.eval_eq_sum_range, hQdeg i, Finset.sum_range_succ, hlead, one_mul] at hev
    have hxeq : (θ - φ (c i)) ^ F.deg = -∑ j ∈ Finset.range F.deg,
        (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).coeff j * (θ - φ (c i)) ^ j := by
      linear_combination hev
    have hval := congrArg ν hxeq
    rw [ν.map_neg, ν.map_pow, ← hγ] at hval
    have hgt : ((((F.deg : ℕ) : ℝ) * γ : ℝ) : WithTop ℝ) < ν (∑ j ∈ Finset.range F.deg,
        (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).coeff j * (θ - φ (c i)) ^ j) := by
      refine ν.map_lt_sum (WithTop.coe_ne_top) fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h2 := h.2 i (F.deg - j) (by omega) (by omega)
      rw [Nat.sub_sub_self hj.le] at h2
      have h3 := (hν _ _ (Nat.cast_nonneg _)).1 h2
      rw [← hcoeff] at h3
      have h4 := admissible_valuation_term_gt ν hγ.symm hγ1 j (F.deg - j) (by omega) h3
      rwa [Nat.add_sub_cancel' hj.le] at h4
    rw [← hval, ← WithTop.coe_nsmul, nsmul_eq_mul] at hgt
    exact lt_irrefl _ hgt
  · intro hr
    refine ⟨hw, fun i l hl1 hl => ?_⟩
    apply (hν _ _ (Nat.cast_nonneg l)).2
    rw [← hcoeff]
    have hcard : Multiset.card (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).roots =
        (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).natDegree :=
      IsAlgClosed.card_roots_eq_natDegree
    have hroots : ∀ r ∈ (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).roots,
        (1 : WithTop ℝ) ≤ ν r := by
      intro r hr'
      have hev : (Polynomial.taylor (φ (c i)) ((F.f i).map φ)).eval r = 0 :=
        (Polynomial.mem_roots (hQmonic i).ne_zero).1 hr'
      rw [Polynomial.taylor_eval] at hev
      have hθ : r + φ (c i) ∈ ((F.f i).map φ).roots :=
        (Polynomial.mem_roots ((F.monic i).map φ).ne_zero).2 hev
      have := hr i _ hθ
      rwa [add_sub_cancel_right] at this
    rw [Polynomial.coeff_eq_esymm_roots_of_card hcard (by rw [hQdeg i]; omega), hQdeg i,
      (hQmonic i).leadingCoeff, one_mul, Nat.sub_sub_self hl, ν.map_mul, ν.map_pow, ν.map_neg,
      ν.map_one, nsmul_zero, zero_add, WithTop.coe_natCast]
    exact admissible_valuation_esymm_ge ν _ hroots l

private theorem admissible_pow_mem_ideal (C : Centre σ k) {d : MvPowerSeries σ k}
    (hd : d ∈ C.ideal 1) : ∀ j : ℕ, d ^ j ∈ C.ideal j
  | 0 => by
    rw [pow_zero, Nat.cast_zero, C.ideal_of_nonpos le_rfl]
    exact Submodule.mem_top
  | j + 1 => by
    rw [pow_succ, Nat.cast_succ]
    exact C.ideal_mul_le j 1 (Ideal.mul_mem_mul (admissible_pow_mem_ideal C hd j) hd)

private theorem admissible_taylor_coeff_mem (C : Centre σ k) (e : ℝ)
    (p : Polynomial (MvPowerSeries σ k)) {d : MvPowerSeries σ k}
    (hp : ∀ n : ℕ, p.coeff n ∈ C.ideal (e - n)) (hd : d ∈ C.ideal 1) (m : ℕ) :
    (Polynomial.taylor d p).coeff m ∈ C.ideal (e - m) := by
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.eval_sum, Polynomial.sum_def]
  refine Ideal.sum_mem _ fun n _ => ?_
  rw [Polynomial.eval_monomial]
  rcases lt_or_ge n m with hnm | hnm
  · rw [Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.zero_mem _
  · have h1 := C.ideal_mul_le (e - n) ((n - m : ℕ) : ℝ)
      (Ideal.mul_mem_mul (hp n) (admissible_pow_mem_ideal C hd (n - m)))
    rw [Nat.cast_sub hnm, show e - n + (n - m) = e - m by ring] at h1
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ h1

theorem admissible_of_sub_mem {c c' : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.Admissible c v) (hc : ∀ i, c' i - c i ∈ v.ideal 1) : F.Admissible c' v := by
  refine ⟨h.1, fun i l hl1 hl => ?_⟩
  have key : Polynomial.taylor (c' i) (F.f i) =
      Polynomial.taylor (c' i - c i) (Polynomial.taylor (c i) (F.f i)) := by
    rw [Polynomial.taylor_taylor, sub_add_cancel]
  rw [key]
  have hp : ∀ n : ℕ, (Polynomial.taylor (c i) (F.f i)).coeff n ∈ v.ideal ((F.deg : ℝ) - n) := by
    intro n
    rcases lt_or_ge n F.deg with hn | hn
    · have h2 := h.2 i (F.deg - n) (by omega) (by omega)
      rw [Nat.sub_sub_self hn.le, Nat.cast_sub hn.le] at h2
      exact h2
    · rw [v.ideal_of_nonpos (by have : (F.deg : ℝ) ≤ n := by exact_mod_cast hn
                                linarith)]
      exact Submodule.mem_top
  have h3 := admissible_taylor_coeff_mem v F.deg _ hp (hc i) (F.deg - l)
  rwa [Nat.cast_sub hl, sub_sub_cancel] at h3

private theorem admissible_ideal_le_of_weight_le {v v' : Centre σ k} (hY : v'.Y = v.Y)
    (hle : ∀ s, v.w s ≤ v'.w s) (a : ℝ) : v.ideal a ≤ v'.ideal a := by
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  refine Ideal.subset_span ⟨b, hb.trans ?_, by rw [hY]⟩
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle s) (Nat.cast_nonneg _)

theorem admissible_of_weight_le {c : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.Admissible c v) (hY : v'.Y = v.Y) (hle : ∀ s, v.w s ≤ v'.w s)
    (hle1 : ∀ s, v'.w s ≤ 1) : F.Admissible c v' := by
  exact ⟨hle1, fun i l hl1 hl => admissible_ideal_le_of_weight_le hY hle l (h.2 i l hl1 hl)⟩

theorem admissible_coeff_mem_maximalIdeal {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.Admissible c v) (i : ι) (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ F.deg) :
    (Polynomial.taylor (c i) (F.f i)).coeff (F.deg - l) ∈ seriesMaximalIdeal σ k :=
  v.ideal_le_seriesMaximalIdeal (Nat.cast_pos.mpr (by omega)) (h.2 i l hl1 hl)

theorem admissible_eq_pow_of_psi_eq_zero {N : ℕ} (g : Gauge N) (hσ : Fintype.card σ ≤ N)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.Admissible c v) (h0 : g.psi v.w = 0)
    (i : ι) : F.f i = (Polynomial.X - Polynomial.C (c i)) ^ F.deg := by
  have hw0 : ∀ s, v.w s = 0 := by
    obtain ⟨e⟩ : Nonempty (σ ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hσ)
    have hsum := g.sum_le_psi v.w e
    rw [h0] at hsum
    have hnn : ∀ s ∈ Finset.univ, 0 ≤ g.c (e s) * v.w s :=
      fun s _ => mul_nonneg (g.pos _).le (v.nonneg s)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hsum (Finset.sum_nonneg hnn))
    intro s
    rcases mul_eq_zero.1 (hz s (Finset.mem_univ s)) with h' | h'
    · exact absurd h' (g.pos _).ne'
    · exact h'
  have hI : ∀ l : ℕ, 1 ≤ l → v.ideal l = ⊥ := by
    intro l hl
    rw [Centre.ideal, Ideal.span_eq_bot]
    rintro _ ⟨b, hb, rfl⟩
    exfalso
    have hb0 : exponentWeight v.w b = 0 := by simp [exponentWeight, hw0]
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    rw [hb0] at hb
    linarith
  have ht : Polynomial.taylor (c i) (F.f i) = Polynomial.X ^ F.deg := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy n F.deg with hn | rfl | hn
    · have h2 := h.2 i (F.deg - n) (by omega) (by omega)
      rw [Nat.sub_sub_self hn.le, hI _ (by omega), Ideal.mem_bot] at h2
      rw [h2, if_neg hn.ne]
    · rw [if_pos rfl, ← F.natDegree_eq i, Polynomial.coeff_taylor_natDegree]
      exact F.monic i
    · rw [if_neg hn.ne', Polynomial.coeff_eq_zero_of_natDegree_lt]
      rwa [Polynomial.natDegree_taylor, F.natDegree_eq i]
  have hback : F.f i = Polynomial.taylor (-(c i)) (Polynomial.taylor (c i) (F.f i)) := by
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [hback, ht, Polynomial.taylor_X_pow, map_neg, ← sub_eq_add_neg]

end MonicSystem

end LargeCharacteristic

end
