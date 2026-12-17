import LargeCharacteristic.LimitLemma.Scale
import LargeCharacteristic.LimitLemma.TraceMap
import LargeCharacteristic.LimitLemma.FineHasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

section TraceStepHelpers

variable {k : Type*} [Field k]

private theorem traceStep_mem_pow_iff {σ : Type*} [Fintype σ] (g : MvPowerSeries σ k) (d : ℕ) :
    g ∈ seriesMaximalIdeal σ k ^ d ↔ ∀ e : σ →₀ ℕ, e.degree < d → coeff e g = 0 := by
  rw [← le_seriesOrder_iff_mem_pow]
  constructor
  · intro h e he
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h)
  · intro h
    exact le_order (fun e he => h e (by exact_mod_cast he))

private theorem traceStep_isAdicComplete (σ : Type*) [Fintype σ] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries σ k)) (MvPowerSeries σ k) := by
  have hI : ∀ n : ℕ, ((IsLocalRing.maximalIdeal (MvPowerSeries σ k)) ^ n • ⊤ :
      Submodule (MvPowerSeries σ k) (MvPowerSeries σ k)) = seriesMaximalIdeal σ k ^ n := by
    intro n
    rw [smul_eq_mul, Ideal.mul_top, seriesMaximalIdeal_eq]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun n => ?_
    have := hx n
    rw [hI, SModEq.sub_mem, sub_zero] at this
    exact this
  · intro f hf
    classical
    let L : MvPowerSeries σ k := fun e => coeff e (f (e.degree + 1))
    refine ⟨L, fun n => ?_⟩
    rw [hI, SModEq.sub_mem, traceStep_mem_pow_iff]
    intro e he
    have hL : coeff e L = coeff e (f (e.degree + 1)) := rfl
    rw [map_sub, hL, sub_eq_zero]
    rcases le_total n (e.degree + 1) with hn | hn
    · have h1 := hf hn
      rw [hI, SModEq.sub_mem, traceStep_mem_pow_iff] at h1
      have := h1 e he
      rwa [map_sub, sub_eq_zero] at this
    · have h1 := hf hn
      rw [hI, SModEq.sub_mem, traceStep_mem_pow_iff] at h1
      have := h1 e (by omega)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm

private theorem traceStep_finSuccEquiv_tailEmb {m : ℕ} (c : MvPowerSeries (Fin m) k) :
    finSuccEquiv k m (tailEmb k m c) = PowerSeries.C c := by
  ext j x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  split_ifs with hj
  · subst hj
    have : (Finsupp.cons 0 x : Fin (m + 1) →₀ ℕ) = Finsupp.embDomain (Fin.succEmb m) x := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi
      · rw [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (Fin.succEmb m) x i).symm
    rw [this]
    exact coeff_embDomain_rename (Fin.succEmb m) c x
  · rw [coeff_zero]
    refine coeff_rename_eq_zero _ _ ?_
    rintro ⟨y, hy⟩
    have h := congrArg (fun f : Fin (m + 1) →₀ ℕ => f 0) hy
    simp only [Finsupp.cons_zero] at h
    rw [Finsupp.mapDomain_of_notMem_range] at h
    · exact hj h.symm
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi

private theorem traceStep_exists_unit_mul {m : ℕ} (g : MvPowerSeries (Fin (m + 1)) k) (h0 : constantCoeff g = 0)
    (h1 : coeff (Finsupp.single 0 1) g ≠ 0) :
    ∃ (u : MvPowerSeries (Fin (m + 1)) k) (c : MvPowerSeries (Fin m) k),
      IsUnit u ∧ constantCoeff c = 0 ∧ g = u * (X 0 - tailEmb k m c) := by
  have := traceStep_isAdicComplete (k := k) (Fin m)
  set G := finSuccEquiv k m g with hG
  have hcoeff : ∀ j, constantCoeff (PowerSeries.coeff j G) = coeff (Finsupp.single 0 j) g := by
    intro j
    rw [← coeff_zero_eq_constantCoeff_apply, hG, coeff_coeff_finSuccEquiv]
    have : (Finsupp.cons j 0 : Fin (m + 1) →₀ ℕ) = Finsupp.single 0 j := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this]
  have hres : ∀ a : MvPowerSeries (Fin m) k, IsLocalRing.residue _ a = 0 ↔ constantCoeff a = 0 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
  have hord : (G.map (IsLocalRing.residue _)).order = ((1 : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, ?_⟩
    · rw [PowerSeries.coeff_map, Ne, hres, hcoeff]
      exact h1
    · intro i hi
      have : i = 0 := by omega
      subst this
      rw [PowerSeries.coeff_map, hres, hcoeff]
      simpa using h0
  have hne : G.map (IsLocalRing.residue _) ≠ 0 := by
    intro h
    rw [h, PowerSeries.order_zero] at hord
    exact ENat.top_ne_natCast 1 hord
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  have hdeg : f.natDegree = 1 := by
    rw [H.natDegree_eq_toNat_order_map, hord]
    rfl
  have hf : f = Polynomial.X + Polynomial.C (f.coeff 0) :=
    H.isDistinguishedAt.monic.eq_X_add_C hdeg
  have hmem : f.coeff 0 ∈ IsLocalRing.maximalIdeal _ := H.isDistinguishedAt.mem (by omega)
  refine ⟨(finSuccEquiv k m).symm h, -(f.coeff 0), ?_, ?_, ?_⟩
  · exact H.isUnit.map _
  · rw [map_neg, neg_eq_zero, ← mem_seriesMaximalIdeal, seriesMaximalIdeal_eq]
    exact hmem
  · apply (finSuccEquiv k m).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_sub, finSuccEquiv_X_zero,
      traceStep_finSuccEquiv_tailEmb, ← hG, H.eq_mul]
    conv_lhs => rw [hf]
    simp only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_neg]
    ring

private theorem traceStep_constantCoeff_algHom {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (h : MvPowerSeries σ k) :
    constantCoeff (f h) = constantCoeff h := by
  by_contra hne
  set d := constantCoeff (f h) - constantCoeff h with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  set h' := h - C (constantCoeff h + d) with hh'
  have hu : IsUnit h' := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hh', map_sub, constantCoeff_C]
    simpa using hd0
  have hfu : IsUnit (f h') := hu.map f
  have hC : ∀ a, f (C a) = C a := fun a => by
    simpa [MvPowerSeries.algebraMap_apply] using f.commutes a
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hh', map_sub, hC, map_sub, constantCoeff_C] at hfu
  simp [hd] at hfu

private theorem traceStep_map_pow_le {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (N : ℕ) {h : MvPowerSeries σ k}
    (hh : h ∈ seriesMaximalIdeal σ k ^ N) : f h ∈ seriesMaximalIdeal τ k ^ N := by
  have hle : Ideal.map f (seriesMaximalIdeal σ k) ≤ seriesMaximalIdeal τ k := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, traceStep_constantCoeff_algHom]
    exact mem_seriesMaximalIdeal.1 hx
  have h2 : Ideal.map f (seriesMaximalIdeal σ k ^ N) ≤ seriesMaximalIdeal τ k ^ N := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hle N
  exact h2 (Ideal.mem_map_of_mem f hh)

private theorem traceStep_algHom_ext {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f g : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (hfg : ∀ s, f (X s) = g (X s)) :
    f = g := by
  classical
  have hpoly : f.comp (MvPolynomial.coeToMvPowerSeries.algHom k) =
      g.comp (MvPolynomial.coeToMvPowerSeries.algHom k) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPolynomial.coe_X, Algebra.algebraMap_self, map_id]
    exact hfg s
  ext1 h
  rw [← sub_eq_zero]
  refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun N => ?_
  set P := MvPowerSeries.truncTotal N h
  have hP : h - (P : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k ^ N := by
    rw [traceStep_mem_pow_iff]
    intro e he
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ he, sub_self]
  have hPP : f (P : MvPowerSeries σ k) = g (P : MvPowerSeries σ k) := by
    have := congrArg (fun φ : MvPolynomial σ k →ₐ[k] MvPowerSeries τ k => φ P) hpoly
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using this
  have e1 : f h - g h = f (h - P) - g (h - P) := by
    rw [map_sub, map_sub, hPP]
    ring
  rw [e1]
  exact Ideal.sub_mem _ (traceStep_map_pow_le f N hP) (traceStep_map_pow_le g N hP)

private theorem traceStep_coeff_pow {σ k : Type*} [CommRing k] (F : MvPowerSeries σ k)
    (wt : (σ →₀ ℕ) → ℝ) (hadd : ∀ a b, wt (a + b) = wt a + wt b) (ord : MonomialOrder σ)
    (m0 : σ →₀ ℕ) (hmin : ∀ e, coeff e F ≠ 0 → wt m0 ≤ wt e)
    (htie : ∀ e, coeff e F ≠ 0 → wt e = wt m0 → ord.toSyn e ≤ ord.toSyn m0) (N : ℕ) :
    (∀ e, coeff e (F ^ N) ≠ 0 → N * wt m0 ≤ wt e) ∧
    (∀ e, coeff e (F ^ N) ≠ 0 → wt e = N * wt m0 → ord.toSyn e ≤ ord.toSyn (N • m0)) ∧
    coeff (N • m0) (F ^ N) = (coeff m0 F) ^ N := by
  classical
  have hw0 : wt 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  induction N with
  | zero =>
    refine ⟨fun e he => ?_, fun e he _ => ?_, ?_⟩
    · rw [pow_zero, coeff_one] at he
      split_ifs at he with h0
      · subst h0
        simp [hw0]
      · exact absurd rfl he
    · rw [pow_zero, coeff_one] at he
      split_ifs at he with h0
      · subst h0
        simp
      · exact absurd rfl he
    · simp
  | succ N ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have key : ∀ x y : σ →₀ ℕ, coeff x (F ^ N) ≠ 0 → coeff y F ≠ 0 →
        wt (x + y) = (N + 1 : ℕ) * wt m0 →
        wt x = N * wt m0 ∧ wt y = wt m0 := by
      intro x y hx hy hxy
      have h1 := ih1 x hx
      have h2 := hmin y hy
      rw [hadd] at hxy
      push_cast at hxy
      constructor <;> linarith
    refine ⟨fun e he => ?_, fun e he hwe => ?_, ?_⟩
    · rw [pow_succ, coeff_mul] at he
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1 : coeff x.1 (F ^ N) ≠ 0 := left_ne_zero_of_mul hne
      have hx2 : coeff x.2 F ≠ 0 := right_ne_zero_of_mul hne
      rw [← hx, hadd]
      have := ih1 _ hx1
      have := hmin _ hx2
      push_cast
      linarith
    · rw [pow_succ, coeff_mul] at he
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1 : coeff x.1 (F ^ N) ≠ 0 := left_ne_zero_of_mul hne
      have hx2 : coeff x.2 F ≠ 0 := right_ne_zero_of_mul hne
      obtain ⟨k1, k2⟩ := key x.1 x.2 hx1 hx2 (by rw [hx]; exact hwe)
      have l1 := ih2 _ hx1 k1
      have l2 := htie _ hx2 k2
      rw [← hx, map_add, succ_nsmul, map_add]
      exact add_le_add l1 l2
    · rw [pow_succ, coeff_mul, pow_succ]
      rw [Finset.sum_eq_single (N • m0, m0)]
      · rw [ih3]
      · intro x hx hxne
        by_contra hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 : coeff x.1 (F ^ N) ≠ 0 := left_ne_zero_of_mul hne
        have hx2 : coeff x.2 F ≠ 0 := right_ne_zero_of_mul hne
        have hwe : wt (x.1 + x.2) = (N + 1 : ℕ) * wt m0 := by
          rw [hx, succ_nsmul, hadd]
          have : ∀ M : ℕ, wt (M • m0) = M * wt m0 := by
            intro M
            induction M with
            | zero => simp [hw0]
            | succ M ihM => rw [succ_nsmul, hadd, ihM]; push_cast; ring
          rw [this]
          push_cast
          ring
        obtain ⟨k1, k2⟩ := key x.1 x.2 hx1 hx2 hwe
        have l1 := ih2 _ hx1 k1
        have l2 := htie _ hx2 k2
        have hsum : ord.toSyn x.1 + ord.toSyn x.2 = ord.toSyn (N • m0) + ord.toSyn m0 := by
          rw [← map_add, ← map_add, hx, succ_nsmul]
        rcases lt_or_eq_of_le l1 with h1 | h1
        · have := add_lt_add_of_lt_of_le h1 l2
          rw [hsum] at this
          exact lt_irrefl _ this
        · have h1' : x.1 = N • m0 := ord.toSyn.injective h1
          have h2' : x.2 = m0 := by
            have := hsum
            rw [h1] at this
            exact ord.toSyn.injective (add_left_cancel this)
          exact hxne (Prod.ext h1' h2')
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (succ_nsmul m0 N).symm) h

private theorem traceStep_pow_le {R : Type*} [Monoid R] (f : R → ℝ≥0∞)
    (hf : ∀ g h, f g + f h ≤ f (g * h)) (g : R) (k : ℕ) : (k : ℝ≥0∞) * f g ≤ f (g ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left ih _).trans (hf _ _)

private theorem traceStep_prod_le {R : Type*} [CommMonoid R] (f : R → ℝ≥0∞)
    (hf : ∀ g h, f g + f h ≤ f (g * h)) {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → R)
    (k : ι → ℕ) : ∑ i ∈ s, (k i : ℝ≥0∞) * f (g i) ≤ f (∏ i ∈ s, g i ^ k i) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha]
  exact (add_le_add (traceStep_pow_le f hf _ _) ih).trans (hf _ _)

private theorem traceStep_le_of_mul_add {U : ℝ≥0∞} {q C L t : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (h : ENNReal.ofReal L ≤ ENNReal.ofReal q * U + ENNReal.ofReal C) (ht : t * q ≤ L - C) :
    ENNReal.ofReal t ≤ U := by
  rcases eq_or_ne U ⊤ with hU | hU
  · simp [hU]
  · rw [← ENNReal.ofReal_toReal hU, ← ENNReal.ofReal_mul hq.le,
      ← ENNReal.ofReal_add (mul_nonneg hq.le ENNReal.toReal_nonneg) hC] at h
    rw [← ENNReal.ofReal_toReal hU]
    apply ENNReal.ofReal_le_ofReal
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hq.le ENNReal.toReal_nonneg) hC)).1 h
    by_contra hlt
    push Not at hlt
    have : q * U.toReal < q * t := mul_lt_mul_of_pos_left hlt hq
    nlinarith

private theorem traceStep_ubar_le_value {p n : ℕ} (S : Setting.{u} p n) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (h : S.Ser) : S.ubar h ≤ V.value h :=
  iSup₂_le fun a ha => V.le_value (hV a a.2 ha)

private theorem traceStep_coeff_cons_zero_tailEmb {k : Type*} [Field k] {m : ℕ}
    (d : MvPowerSeries (Fin m) k) (ν : Fin m →₀ ℕ) :
    coeff (Finsupp.cons 0 ν) (tailEmb k m d) = coeff ν d := by
  have : (Finsupp.cons 0 ν : Fin (m + 1) →₀ ℕ) = Finsupp.embDomain (Fin.succEmb m) ν := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    · rw [Finsupp.cons_succ]
      exact (Finsupp.embDomain_apply_self (Fin.succEmb m) ν i).symm
  rw [this]
  exact coeff_embDomain_rename (Fin.succEmb m) d ν

private theorem traceStep_value_unit {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {u : MvPowerSeries σ k} (hu : IsUnit u) : C.value u = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h := C.value_mul (v : MvPowerSeries σ k) (↑v⁻¹ : MvPowerSeries σ k)
  rw [Units.mul_inv, C.value_one] at h
  exact (add_eq_zero.1 h.symm).1

end TraceStepHelpers

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

include P in
private theorem traceStep_constM_ge : 4 ≤ P.constM := by
  have hc1 : g.c (Fin.last (n + 1)) ≤ g.c 1 :=
    g.strictAnti.antitone (Fin.le_last _)
  have hcl : 0 < g.c (Fin.last (n + 1)) := g.pos _
  have hρ : 1 ≤ g.c 1 / g.c (Fin.last (n + 1)) := by
    rw [le_div_iff₀ hcl]
    linarith
  have hκ0 : 0 < gaugeKappa (n + 2 - 1) := by
    unfold gaugeKappa
    positivity
  have hκ1 : gaugeKappa (n + 2 - 1) ≤ 1 := by
    unfold gaugeKappa
    have : (1 / 6 : ℝ) ^ (n + 2 - 1 - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hB : 1 ≤ gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
    unfold gaugeBstar gaugeC0
    rw [le_div_iff₀ hκ0]
    have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hL : 100 ≤ gaugeLn (n + 2) := by
    unfold gaugeLn gaugeL
    have : (1 : ℝ) ≤ (2 * 100) ^ ((n + 2) ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith
  unfold constM gaugeM
  have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * gaugeLn (n + 2) := by nlinarith
  have h2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * gaugeLn (n + 2) *
      gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in

theorem exists_trace_series [Fact p.Prime] (hG : ConditionG (n + 2) g.c p)
    (hw : ∀ i, 0 < S.centre.w i) (heta : 0 < P.eta) {sc : P.ScaleData} (pr : P.ScalePair sc)
    (hB : pr.ConditionBPrime) :
    ∃ (c₁ : MvPowerSeries (Fin (n + 1)) S.k) (_ : constantCoeff c₁ = 0),
      ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar (X 0 - S.embA c₁) ∧
      ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ (P.vZ pr.Za).value (c₁ - pr.c0) := by
  classical
  obtain ⟨Q, j, ga, ord, φ, hφ, hj, -, hga, hcoeff, hval, htie, hub⟩ := hB

  have hRpos : 0 < S.maxWeight := lt_of_lt_of_le (P.b_pos 0) (P.b_le 0)
  have hM := P.traceStep_constM_ge
  have hMpos : 0 < P.constM := by linarith
  have hZ1 : 0 < sc.Z1 := by
    have h1 := sc.Z1_ge
    have h2 : P.eta ≤ max P.eta P.deltaLow := le_max_left _ _
    unfold gaugeL at h1
    nlinarith
  have hXpos : 0 < sc.Xs := lt_of_lt_of_le (by positivity) sc.Xs_ge
  have hXle : sc.Xs ≤ S.maxWeight / 10000 := by
    have := sc.Xs_le_delta
    unfold gaugeDelta at this
    linarith
  have hΔ : 0 ≤ P.deltaLow := P.defect_nonneg
  have hZa : (pr.Za : ℝ) ≤ sc.Z1 := by
    have := pr.Za_le
    linarith

  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ((j : ℝ) * S.maxWeight / sc.Xs) hp1
  set q : ℕ := p ^ e with hqdef
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hqR : (q : ℝ) = (p : ℝ) ^ e := by rw [hqdef, Nat.cast_pow]
  clear_value q
  have hqX : (j : ℝ) * S.maxWeight ≤ q * sc.Xs := by
    rw [hqR]
    have := (div_lt_iff₀ hXpos).1 he
    linarith
  set N : ℕ := (2 * q - 1) / j with hNdef
  set s : ℕ := (2 * q - 1) % j with hsdef
  have hNs : j * N + s = 2 * q - 1 := Nat.div_add_mod _ _
  have hs : s < j := Nat.mod_lt _ (by omega)
  clear_value N s
  have hNjR : ((N : ℝ) * j) ≤ 2 * q - 1 ∧ 2 * (q : ℝ) - j ≤ (N : ℝ) * j := by
    have h1 : ((j * N + s : ℕ) : ℝ) = ((2 * q - 1 : ℕ) : ℝ) := by rw [hNs]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * q by omega)] at h1
    have h2 : (s : ℝ) + 1 ≤ j := by exact_mod_cast hs
    constructor <;> nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hNga : N * ga.degree ≤ q - 1 := by
    have h1 : (N : ℝ) * ga.degree ≤ (N : ℝ) * (2 * j / P.constM) :=
      mul_le_mul_of_nonneg_left hga.le (Nat.cast_nonneg _)
    have h2 : (N : ℝ) * (2 * j / P.constM) = 2 * ((N : ℝ) * j) / P.constM := by ring
    have h3 : 2 * ((N : ℝ) * j) / P.constM ≤ 2 * ((N : ℝ) * j) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hM
    have h4 : ((N * ga.degree : ℕ) : ℝ) < q := by
      push_cast
      nlinarith [hNjR.1]
    have h5 : N * ga.degree < q := by exact_mod_cast h4
    omega
  have hNgai : ∀ i, N * ga i ≤ q - 1 := fun i =>
    le_trans (Nat.mul_le_mul_left _ (Finsupp.le_degree i ga)) hNga

  set ψ : S.Ser ≃ₐ[S.k] S.Ser := φ.symm with hψdef
  have hψ : ∀ i, ψ (X i) = pr.V1.Y i := fun i => by
    rw [hψdef, AlgEquiv.symm_apply_eq, hφ]
  set m0 : Fin (n + 2) →₀ ℕ := Finsupp.cons j ga with hm0
  set G0 := φ Q with hG0
  set a := coeff m0 G0 with hadef
  have ha : a ≠ 0 := hcoeff
  set wt : (Fin (n + 2) →₀ ℕ) → ℝ := exponentWeight (P.om1 sc.Z1 sc.Xs) with hwt
  have hwt0 : ∀ e', 0 ≤ wt e' := fun e' =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (sc.om1_nonneg s)
  have hmin : ∀ e', coeff e' G0 ≠ 0 → wt m0 ≤ wt e' := by
    intro e' he'
    have h1 : pr.V1.value Q ≤ ENNReal.ofReal (wt e') := by
      rw [pr.V1.value_eq_iInf hφ Q]
      exact iInf₂_le (f := fun (b : Fin (n + 2) →₀ ℕ) (_ : coeff b (φ Q) ≠ 0) =>
        ENNReal.ofReal (exponentWeight pr.V1.w b)) e' he'
    rw [hval] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hwt0 e')).1 h1
  obtain ⟨-, -, hpowc⟩ := traceStep_coeff_pow G0 wt (exponentWeight_add _) ord m0 hmin
    (fun e' he' hwe => htie e' he' hwe) N
  set μ : Fin (n + 2) →₀ ℕ :=
    Finsupp.cons s (Finsupp.equivFunOnFinite.symm (fun i : Fin (n + 1) => q - 1 - N * ga i)) with hμ
  set Hp : S.Ser := C (a ^ N)⁻¹ * (monomial μ 1 * G0 ^ N) with hHp
  set H : S.Ser := ψ Hp with hHdef
  have hψsymm : ψ.symm = φ := by rw [hψdef, AlgEquiv.symm_symm]
  have hHsymm : ψ.symm H = Hp := ψ.symm_apply_apply _
  have hHorig : H = C (a ^ N)⁻¹ * ((∏ t, pr.V1.Y t ^ μ t) * Q ^ N) := by
    rw [hHdef, hHp, map_mul, map_mul, map_pow, ← centreIdeal_prod_X_pow, map_prod]
    simp_rw [map_pow, hψ]
    rw [hψdef, hG0, AlgEquiv.symm_apply_apply]
    congr 1
    simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes (a ^ N)⁻¹
  set E : Fin (n + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => q - 1) +
    q • Finsupp.single 0 1 with hE
  have hμE : μ ≤ E := by
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · simp [hμ, hE]
      omega
    · simp [hμ, hE]
  have hEμ : E - μ = N • m0 := by
    ext t
    rw [Finsupp.tsub_apply]
    refine Fin.cases ?_ (fun i => ?_) t
    · have hE0 : E 0 = q - 1 + q := by simp [hE]
      have hμ0 : μ 0 = s := by simp [hμ]
      have hm00 : (N • m0) 0 = N * j := by simp [hm0]
      rw [hE0, hμ0, hm00]
      have h2 : q - 1 + q = j * N + s := by rw [hNs]; omega
      rw [h2, Nat.add_sub_cancel, mul_comm]
    · have hE0 : E i.succ = q - 1 := by simp [hE]
      have hμ0 : μ i.succ = q - 1 - N * ga i := by simp [hμ]
      have hm00 : (N • m0) i.succ = N * ga i := by simp [hm0]
      rw [hE0, hμ0, hm00]
      exact Nat.sub_sub_self (hNgai i)
  have hcoefE : coeff E Hp = 1 := by
    rw [hHp, coeff_C_mul, coeff_monomial_mul, if_pos hμE, one_mul, hEμ, hpowc]
    exact inv_mul_cancel₀ (pow_ne_zero _ ha)

  obtain ⟨ℓ0, hℓ0, hℓ01⟩ := exists_traceFunctional_ne_zero (p := p) e (one_ne_zero : (1 : S.k) ≠ 0)
  set ℓ : S.k →+ S.k := (AddMonoidHom.mulLeft (ℓ0 1)⁻¹).comp ℓ0 with hℓdef
  have hℓ : ∀ a' c : S.k, ℓ (a' ^ (p ^ e) * c) = a' * ℓ c := by
    intro a' c
    simp only [hℓdef, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, hℓ0]
    ring
  have hℓ1 : ℓ 1 = 1 := by
    simp only [hℓdef, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    exact inv_mul_cancel₀ hℓ01
  set y := traceMap (p ^ e) ℓ ψ H with hydef
  have hy1 : coeff (Finsupp.single 0 1) (φ y) = 1 := by
    rw [← hψsymm]
    refine coeff_traceMap_single ℓ hℓ1 ψ H 0 ?_
    rw [hHsymm, ← hqdef]
    exact hcoefE

  have hTs : ∀ i, pr.V1.Y i.succ = S.embA (P.Xp i) := fun i => by
    simp [ScalePair.V1, splitCentre]
  have hdeg : (ga.degree : ℝ) = ∑ i, (ga i : ℝ) := by
    rw [Finsupp.degree_eq_sum]
    push_cast
    rfl
  have hcastμ : ∀ i, ((q - 1 - N * ga i : ℕ) : ℝ) = (q : ℝ) - 1 - N * ga i := by
    intro i
    rw [Nat.cast_sub (hNgai i), Nat.cast_sub hq1]
    push_cast
    ring
  have hμs : ∀ i, μ i.succ = q - 1 - N * ga i := fun i => by simp [hμ]
  set K : ℝ := j * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i + sc.Z1 * ga.degree with hK
  have hKQ : ENNReal.ofReal K ≤ S.ubar Q := hub.le
  have hRX : 0 ≤ S.maxWeight - sc.Xs := by linarith
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∑ i, (ga i : ℝ) * P.b i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (P.b_pos i).le
    have h2 : 0 ≤ sc.Z1 * ga.degree := mul_nonneg hZ1.le (Nat.cast_nonneg _)
    have h3 : 0 ≤ (j : ℝ) * (S.maxWeight - sc.Xs) := mul_nonneg (Nat.cast_nonneg _) hRX
    linarith

  have hlow : ∀ f : S.Ser → ℝ≥0∞, (∀ g h, f g + f h ≤ f (g * h)) →
      ∑ i, ((q - 1 - N * ga i : ℕ) : ℝ≥0∞) * f (S.embA (P.Xp i)) + (N : ℝ≥0∞) * f Q ≤ f H := by
    intro f hf
    rw [hHorig]
    refine le_trans ?_ (le_trans (le_add_left le_rfl) (hf _ _))
    refine le_trans ?_ (hf _ _)
    refine add_le_add ?_ (traceStep_pow_le f hf Q N)
    refine le_trans ?_ (traceStep_prod_le f hf Finset.univ pr.V1.Y μ)
    rw [Fin.sum_univ_succ (f := fun t => (μ t : ℝ≥0∞) * f (pr.V1.Y t))]
    refine le_trans ?_ (le_add_left le_rfl)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hTs i, hμs i]

  have hbe0 : ∀ i, 0 ≤ P.be i := fun i => ENNReal.toReal_nonneg
  have hbeb : ∀ i, P.be i ≤ P.b i := fun i => P.be_le_b i
  have hsumw : ∑ i, S.centre.w i = S.maxWeight + P.deltaLow + ∑ i, P.be i := by
    rw [Fin.sum_univ_succ, P.w_zero]
    have : P.deltaLow = ∑ i : Fin (n + 1), S.centre.w i.succ - ∑ i, P.be i := rfl
    linarith
  have hubarQ : ∀ i, ENNReal.ofReal (P.be i) ≤ S.ubar (S.embA (P.Xp i)) := fun i =>
    le_trans ENNReal.ofReal_toReal_le (P.ubar_tail_le (P.Xp i))
  set L1 : ℝ := ∑ i, ((q - 1 - N * ga i : ℕ) : ℝ) * P.be i + N * K with hL1
  have hL1H : ENNReal.ofReal L1 ≤ S.ubar H := by
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add (Finset.sum_le_sum fun i _ =>
      mul_le_mul' le_rfl (hubarQ i)) (mul_le_mul' le_rfl hKQ))
      (hlow S.ubar (S.ubar_add_ubar_le_ubar_mul hw)))
    rw [hL1, ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (hbe0 i)) (mul_nonneg (Nat.cast_nonneg _) hK0), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hbe0 i))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hL1ge : (q - 1 : ℝ) * ∑ i, P.be i + N * j * (S.maxWeight - sc.Xs) ≤ L1 := by
    have h1 : ∑ i, ((q - 1 - N * ga i : ℕ) : ℝ) * P.be i =
        (q - 1 : ℝ) * ∑ i, P.be i - N * ∑ i, (ga i : ℝ) * P.be i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcastμ i]
      ring
    have h2 : ∑ i, (ga i : ℝ) * P.be i ≤ ∑ i, (ga i : ℝ) * P.b i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbeb i) (Nat.cast_nonneg _)
    have h3 : 0 ≤ (N : ℝ) * (∑ i, (ga i : ℝ) * P.b i - ∑ i, (ga i : ℝ) * P.be i) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h4 : 0 ≤ (N : ℝ) * (sc.Z1 * ga.degree) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hZ1.le (Nat.cast_nonneg _))
    rw [hL1, h1, hK]
    nlinarith
  have hUb := S.ubar_le_traceMap hw e ℓ hℓ pr.V1.isParameters ψ hψ H
  rw [show ((p ^ e : ℕ) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) by rw [← hqdef, ENNReal.ofReal_natCast],
    show ((p ^ e : ℕ) : ℝ) = (q : ℝ) by rw [hqdef]] at hUb
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hsw0 : 0 ≤ ((q : ℝ) - 1) * ∑ i, S.centre.w i :=
    mul_nonneg (by have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
                   linarith) (Finset.sum_nonneg fun i _ => (hw i).le)
  have hyU : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs - P.deltaLow) ≤ S.ubar y := by
    refine traceStep_le_of_mul_add hq0 hsw0 (hL1H.trans hUb) ?_
    rw [hsumw]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have e1 : 0 ≤ ((N : ℝ) * j - (2 * q - j)) * (S.maxWeight - sc.Xs) :=
      mul_nonneg (by linarith [hNjR.2]) hRX
    have e2 : 0 ≤ (j : ℝ) * sc.Xs := mul_nonneg (by linarith) hXpos.le
    linarith [hL1ge, e1, e2, hqX, hRpos, hΔ]

  have hV0dom : S.Dominates pr.V0 :=
    P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates
  have hV0Y : ∀ i, pr.V0.Y i = pr.V1.Y i := fun i => rfl
  have hV0w : ∀ i, pr.V0.w i.succ = min (P.b i + pr.Za) S.maxWeight := fun i => by
    simp [ScalePair.V0, centreVCap, splitCentre]
  have hV0w0 : pr.V0.w 0 = S.maxWeight := by
    simp [ScalePair.V0, centreVCap, splitCentre]
  set om : Fin (n + 1) → ℝ := fun i => min (P.b i + pr.Za) S.maxWeight with hom
  have hom0 : ∀ i, 0 ≤ om i := fun i => le_min (add_nonneg (P.b_pos i).le pr.Za.2) hRpos.le
  have homb : ∀ i, om i ≤ P.b i + pr.Za := fun i => min_le_left _ _
  have hV0Ts : ∀ i, ENNReal.ofReal (om i) ≤ pr.V0.value (S.embA (P.Xp i)) := fun i => by
    have h := pr.V0.value_Y_ge i.succ
    rw [hV0w i, hV0Y, hTs i] at h
    exact h
  have hsV0 : ∑ i, pr.V0.w i = S.maxWeight + ∑ i, om i := by
    rw [Fin.sum_univ_succ, hV0w0]
    simp only [hV0w, hom]
  clear_value om
  have hKV : ENNReal.ofReal K ≤ pr.V0.value Q :=
    hKQ.trans (traceStep_ubar_le_value S hV0dom Q)
  set L2 : ℝ := ∑ i, ((q - 1 - N * ga i : ℕ) : ℝ) * om i + N * K with hL2
  have hL2H : ENNReal.ofReal L2 ≤ pr.V0.value H := by
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add (Finset.sum_le_sum fun i _ =>
      mul_le_mul' le_rfl (hV0Ts i)) (mul_le_mul' le_rfl hKV))
      (hlow pr.V0.value fun g h => le_of_eq (pr.V0.value_mul g h).symm))
    rw [hL2, ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (hom0 i)) (mul_nonneg (Nat.cast_nonneg _) hK0), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hom0 i))]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hL2ge : (q - 1 : ℝ) * ∑ i, om i + N * j * (S.maxWeight - sc.Xs) ≤ L2 := by
    have h1 : ∑ i, ((q - 1 - N * ga i : ℕ) : ℝ) * om i =
        (q - 1 : ℝ) * ∑ i, om i - N * ∑ i, (ga i : ℝ) * om i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcastμ i]
      ring
    have h2 : ∑ i, (ga i : ℝ) * om i ≤ ∑ i, (ga i : ℝ) * P.b i + pr.Za * ga.degree := by
      rw [hdeg, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (homb i) (Nat.cast_nonneg (ga i) : (0 : ℝ) ≤ ga i)
      linarith
    have h3 : 0 ≤ (N : ℝ) * (∑ i, (ga i : ℝ) * P.b i + pr.Za * ga.degree -
        ∑ i, (ga i : ℝ) * om i) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h4 : 0 ≤ (N : ℝ) * ((sc.Z1 - pr.Za) * ga.degree) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    rw [hL2, h1, hK]
    nlinarith
  have hV := value_le_traceMap e ℓ hℓ pr.V0 ψ (fun s => hψ s) H
  rw [show ((p ^ e : ℕ) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) by rw [← hqdef, ENNReal.ofReal_natCast],
    show ((p ^ e : ℕ) : ℝ) = (q : ℝ) by rw [hqdef]] at hV
  have hsw0' : 0 ≤ ((q : ℝ) - 1) * ∑ i, pr.V0.w i :=
    mul_nonneg (by have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
                   linarith) (Finset.sum_nonneg fun i _ => pr.V0.nonneg i)
  have hyV : ENNReal.ofReal (S.maxWeight - 3 * sc.Xs) ≤ pr.V0.value y := by
    refine traceStep_le_of_mul_add hq0 hsw0' (hL2H.trans hV) ?_
    rw [hsV0]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have e1 : 0 ≤ ((N : ℝ) * j - (2 * q - j)) * (S.maxWeight - sc.Xs) :=
      mul_nonneg (by linarith [hNjR.2]) hRX
    have e2 : 0 ≤ (j : ℝ) * sc.Xs := mul_nonneg (by linarith) hXpos.le
    linarith [hL2ge, e1, e2, hqX, hRpos]

  have hφ0 : ∀ i, φ (pr.V0.Y i) = X i := hφ
  have hcc : constantCoeff (φ y) = 0 := by
    by_contra hne
    have h0 : coeff 0 (φ y) ≠ 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
    have h1 : pr.V0.value y ≤ ENNReal.ofReal (exponentWeight pr.V0.w 0) := by
      rw [pr.V0.value_eq_iInf hφ0 y]
      exact iInf₂_le (f := fun (b : Fin (n + 2) →₀ ℕ) (_ : coeff b (φ y) ≠ 0) =>
        ENNReal.ofReal (exponentWeight pr.V0.w b)) 0 h0
    rw [exponentWeight_zero, ENNReal.ofReal_zero] at h1
    have h2 := hyV.trans h1
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
    linarith
  obtain ⟨u, d, hu, hd, hfac⟩ := traceStep_exists_unit_mul (φ y) hcc (by rw [hy1]; exact one_ne_zero)
  obtain ⟨φ', hφ'⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  set χ := φ'.symm with hχdef
  have hχ : ∀ i, χ (X i) = P.Xp i := fun i => by
    rw [hχdef, AlgEquiv.symm_apply_eq, hφ']
  have hcomp : ψ.toAlgHom.comp (tailEmb S.k (n + 1)) =
      (tailEmb S.k (n + 1)).comp χ.toAlgHom := by
    refine traceStep_algHom_ext _ _ fun i => ?_
    show ψ (tailEmb S.k (n + 1) (X i)) = tailEmb S.k (n + 1) (χ (X i))
    rw [show tailEmb S.k (n + 1) (X i) = X i.succ from MvPowerSeries.rename_X _ _, hψ, hTs, hχ]
  have hψtail : ψ (tailEmb S.k (n + 1) d) = S.embA (χ d) := by
    have := congrArg (fun F => F d) hcomp
    simpa using this
  refine ⟨pr.c0 + χ d, ?_, ?_⟩
  · have h1 : constantCoeff (χ d) = 0 := by
      rw [show χ d = χ.toAlgHom d from rfl, traceStep_constantCoeff_algHom]
      exact hd
    rw [map_add, pr.constantCoeff_c0, h1, add_zero]
  have hx : X 0 - S.embA (pr.c0 + χ d) = ψ (X 0 - tailEmb S.k (n + 1) d) := by
    rw [map_sub, hψ, hψtail, map_add]
    simp only [ScalePair.V1, splitCentre, Fin.cons_zero]
    ring
  have hyfac : y = ψ u * (X 0 - S.embA (pr.c0 + χ d)) := by
    rw [hx, ← map_mul, ← hfac, ← hψsymm, AlgEquiv.apply_symm_apply]
  have hψu : IsUnit (ψ u) := hu.map ψ
  refine ⟨?_, ?_⟩
  · refine hyU.trans ?_
    obtain ⟨v, hv⟩ := hψu
    have h2 : X 0 - S.embA (pr.c0 + χ d) = ((v⁻¹ : S.Serˣ) : S.Ser) * y := by
      rw [hyfac, ← hv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h2]
    exact le_trans (le_add_left le_rfl) (S.ubar_add_ubar_le_ubar_mul hw _ _)
  · have h1 : pr.V0.value (X 0 - S.embA (pr.c0 + χ d)) = pr.V0.value y := by
      rw [hyfac, pr.V0.value_mul, traceStep_value_unit _ hψu, zero_add]
    have h2 := hyV.trans h1.symm.le
    rw [pr.V0.value_eq_iInf hφ0, hx, ← hψsymm, AlgEquiv.symm_apply_apply] at h2
    rw [add_sub_cancel_left, (P.vZ pr.Za).value_eq_iInf (φ := φ') hφ' (χ d), hχdef,
      AlgEquiv.apply_symm_apply]
    refine le_iInf₂ fun ν hν => ?_
    have hc : coeff (Finsupp.cons 0 ν) (X 0 - tailEmb S.k (n + 1) d) ≠ 0 := by
      rw [map_sub, traceStep_coeff_cons_zero_tailEmb, coeff_X]
      rw [if_neg]
      · simpa using hν
      · intro h
        have := congrArg (fun f : Fin (n + 2) →₀ ℕ => f 0) h
        simp at this
    refine le_trans (h2.trans (iInf₂_le (f := fun (b : Fin (n + 2) →₀ ℕ)
      (_ : coeff b (X 0 - tailEmb S.k (n + 1) d) ≠ 0) =>
        ENNReal.ofReal (exponentWeight pr.V0.w b)) _ hc)) ?_
    apply ENNReal.ofReal_le_ofReal
    have hl : exponentWeight pr.V0.w (Finsupp.cons 0 ν) = ∑ i, (ν i : ℝ) * om i := by
      rw [exponentWeight, Fin.sum_univ_succ (f := fun t : Fin (n + 2) =>
        ((Finsupp.cons 0 ν t : ℕ) : ℝ) * pr.V0.w t)]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ, Nat.cast_zero, zero_mul, zero_add, hV0w]
      rw [hom]
    have hr : exponentWeight (P.vZ pr.Za).w ν = ∑ i, (ν i : ℝ) * (P.b i + pr.Za) := rfl
    rw [hl, hr]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (homb i) (Nat.cast_nonneg _)

end ProjectedData

end LimitLemma

end LargeCharacteristic

end
