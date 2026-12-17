import LargeCharacteristic.LimitLemma.RootData
import LargeCharacteristic.LimitLemma.Projection
import LargeCharacteristic.LimitLemma.WeierstrassPrep

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}

def zPrime (P : ProjectedData g S) (ep0 : ℝ) : ℝ≥0 :=
  ((P.Z0 : ℝ) - ep0).toNNReal

structure WeierstrassData (P : ProjectedData g S) (sc : P.ScaleData) (pr : P.ScalePair sc)
    (ep0 : ℝ) where

  Q : S.Ser

  j0 : ℕ

  ga : Fin (n + 1) →₀ ℕ
  j0_pos : 1 ≤ j0
  ga_low : ∀ i, ga i ≠ 0 → P.IsLow sc.Z1 i.succ
  ga_small : (ga.degree : ℝ) < 2 * j0 / P.constM
  ubar_Q : ENNReal.ofReal (j0 * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i +
    sc.Z1 * ga.degree) < S.ubar Q

  N : ℕ
  N_pos : 1 ≤ N

  a : ℝ
  a_eq : a = N * (S.ubar Q).toReal

  Qt : S.Ser
  ubar_Qt : ENNReal.ofReal (j0 * S.maxWeight * (1 - 2 * gaugeDelta)) ≤ S.ubar Qt
  coeff_Qt : coeff (Finsupp.single 0 j0) Qt ≠ 0

  W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)
  isWeierstrass : IsWeierstrassPoly W

  Qplus : S.Ser

  U : S.Ser
  isUnit_U : IsUnit U
  Qplus_eq : Qplus = U * rootPolySeries S pr.c0 W
  ubar_Qplus : ENNReal.ofReal a ≤ S.ubar Qplus
  coeff_Qplus : ∃ φ : S.Ser ≃ₐ[S.k] S.Ser, (∀ i, φ (pr.V1.Y i) = X i) ∧
    coeff (Finsupp.cons (N * j0) (N • ga)) (φ Qplus) ≠ 0
  ubar_W : ENNReal.ofReal a ≤ S.ubar (rootPolySeries S pr.c0 W)
  natDegree_le : (W.natDegree : ℝ) ≤ N * j0 * (1 + 4 * gaugeDelta)
  a_le : a ≤ 2 * (N * j0) * S.maxWeight
  Ord_ge : ((a / S.maxWeight : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).Ord W
  a_ge : N * j0 * (1 - gaugeDelta) ≤ a / S.maxWeight
  natDegree_sub_le : (W.natDegree : ℝ) - a / S.maxWeight ≤ 5 * gaugeDelta * (N * j0)

variable [Fact p.Prime] {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc}
  {ep0 : ℝ}

private theorem goodWeierstrass_exists_roots {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
    [IsAlgClosed K] (f : A →+* K) (q : Polynomial A) (hq : q.Monic) :
    ∃ th : Fin q.natDegree → K, q.map f = ∏ a, (Polynomial.X - Polynomial.C (th a)) := by
  classical
  have hpm : (q.map f).Monic := hq.map f
  have hdeg : (q.map f).natDegree = q.natDegree := hq.natDegree_map f
  have hcard : Multiset.card (q.map f).roots = (q.map f).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hlen : q.natDegree = ((q.map f).roots.toList).length := by
    rw [Multiset.length_toList, hcard, hdeg]
  refine ⟨fun a => ((q.map f).roots.toList)[(a.cast hlen).1], ?_⟩
  calc q.map f = ((q.map f).roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
        (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm hcard).symm
    _ = (((q.map f).roots.toList).map fun x => Polynomial.X - Polynomial.C x).prod := by
        conv_lhs => rw [← Multiset.coe_toList (q.map f).roots]
        rw [Multiset.map_coe, Multiset.prod_coe]
    _ = ∏ i : Fin ((q.map f).roots.toList).length,
          (Polynomial.X - Polynomial.C ((q.map f).roots.toList)[i.1]) :=
        (Fin.prod_univ_fun_getElem _ fun x => Polynomial.X - Polynomial.C x).symm
    _ = _ := (Fin.prod_congr' (fun i : Fin ((q.map f).roots.toList).length =>
          Polynomial.X - Polynomial.C ((q.map f).roots.toList)[i.1]) hlen).symm

private theorem goodWeierstrass_min_coe (v : WithTop ℝ) {t d : ℝ} (htd : t ≤ d) :
    min v (t : WithTop ℝ) = ((min (v.untopD d) t : ℝ) : WithTop ℝ) := by
  induction v using WithTop.recTopCoe with
  | top => simp [min_eq_right htd]
  | coe x => simp

private theorem goodWeierstrass_coe_le_toWithTop (x : ℝ) :
    (x : WithTop ℝ) ≤ centreValuation_toWithTop (ENNReal.ofReal x) := by
  show (x : WithTop ℝ) ≤ centreValuation_toWithTop ((x.toNNReal : ℝ≥0) : ℝ≥0∞)
  rw [centreValuation_toWithTop_coe, WithTop.coe_le_coe]
  exact Real.le_coe_toNNReal x

private theorem goodWeierstrass_toWithTop_ofReal {x : ℝ} (hx : 0 ≤ x) :
    centreValuation_toWithTop (ENNReal.ofReal x) = (x : WithTop ℝ) := by
  show centreValuation_toWithTop ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = (x : WithTop ℝ)
  rw [centreValuation_toWithTop_coe, Real.coe_toNNReal x hx]

private theorem goodWeierstrass_centreValuation_nonneg {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) (g : MvPowerSeries σ k) : 0 ≤ centreValuation C g := by
  rw [centreValuation_apply, ← centreValuation_toWithTop_zero]
  exact centreValuation_toWithTop_monotone bot_le

private theorem goodWeierstrass_mem_of_dominates {V : Centre (Fin (n + 2)) S.k} (hV : S.Dominates V)
    {a : ℝ} {h : S.Ser} (hh : ENNReal.ofReal a ≤ S.ubar h) : h ∈ V.ideal a := by
  rw [V.ideal_eq_iInf_lt]
  refine (Submodule.mem_iInf _).2 fun a' => (Submodule.mem_iInf _).2 fun ha' => ?_
  rcases lt_or_ge a' 0 with h0 | h0
  · rw [V.ideal_of_nonpos h0.le]
    exact Submodule.mem_top
  · have hlt : ENNReal.ofReal a' < S.ubar h :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).2 ha') hh
    unfold Setting.ubar at hlt
    obtain ⟨b, hb⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hbm, hb'⟩ := lt_iSup_iff.1 hb
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0] at hb'
    exact V.ideal_antitone hb'.le (hV b b.2 hbm)

private theorem goodWeierstrass_value_embA (c : MvPowerSeries (Fin (n + 1)) S.k)
    (hc : constantCoeff c = 0) (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (Ct : Centre (Fin (n + 1)) S.k) (hY : ∀ i, Ct.Y i = P.Xp i) (hwt : ∀ i, Ct.w i = ω i.succ)
    (h : MvPowerSeries (Fin (n + 1)) S.k) :
    Ct.value h ≤ (P.splitCentre c hc ω hω).value (S.embA h) := by
  refine iSup₂_le fun a ha => (P.splitCentre c hc ω hω).le_value ?_
  exact tailEmb_map_ideal_le Ct _ (fun i => by simp [splitCentre, hY])
    (fun i => by simp [splitCentre, hwt]) a (Ideal.mem_map_of_mem _ ha)

private theorem goodWeierstrass_infinite {k : Type*} [Field k] [IsSepClosed k] : Infinite k := by
  classical
  apply Infinite.of_not_fintype
  intro hfin
  set q := Fintype.card k
  set f := (Polynomial.X : Polynomial k) ^ (q + 1) - 1
  have hfsep : f.Separable := Polynomial.separable_X_pow_sub_C 1 (by simp [q]) one_ne_zero
  apply Nat.not_succ_le_self q
  have hroot : q.succ = Fintype.card (f.rootSet k) := by
    rw [Polynomial.card_rootSet_eq_natDegree hfsep (by simpa using IsSepClosed.splits_of_separable f hfsep)]
    unfold f
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  rw [hroot]
  exact Fintype.card_le_of_injective _ Subtype.coe_injective

private theorem goodWeierstrass_exponentWeight_nsmul {σ : Type*} [Fintype σ] (w : σ → ℝ) (m : ℕ)
    (e : σ →₀ ℕ) : exponentWeight w (m • e) = m * exponentWeight w e := by
  simp only [exponentWeight, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem goodWeierstrass_coeff_pow_lead {σ k : Type*} [Fintype σ] [Field k]
    (ord : MonomialOrder σ) (w : σ → ℝ) (f : MvPowerSeries σ k) (e0 : σ →₀ ℕ) (w0 : ℝ)
    (hw0 : exponentWeight w e0 = w0) (hmin : ∀ e, coeff e f ≠ 0 → w0 ≤ exponentWeight w e)
    (hlead : ∀ e, coeff e f ≠ 0 → exponentWeight w e = w0 → ord.toSyn e ≤ ord.toSyn e0) :
    ∀ m : ℕ, (∀ d, coeff d (f ^ m) ≠ 0 → m * w0 ≤ exponentWeight w d ∧
        (exponentWeight w d = m * w0 → ord.toSyn d ≤ ord.toSyn (m • e0))) ∧
      coeff (m • e0) (f ^ m) = coeff e0 f ^ m := by
  classical
  intro m
  induction m with
  | zero =>
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [pow_zero, coeff_one] at hd
      split_ifs at hd with h0
      · subst h0
        simp
      · exact absurd rfl hd
    · simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [pow_succ, coeff_mul] at hd
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have ha := left_ne_zero_of_mul hpne
      have hb := right_ne_zero_of_mul hpne
      obtain ⟨h1, h2⟩ := ih1 p.1 ha
      have h3 := hmin p.2 hb
      have hwd : exponentWeight w d = exponentWeight w p.1 + exponentWeight w p.2 := by
        rw [← hp, exponentWeight_add]
      refine ⟨by rw [hwd]; push_cast; linarith, fun heq => ?_⟩
      have e1 : exponentWeight w p.1 = m * w0 := by push_cast at heq; linarith
      have e2 : exponentWeight w p.2 = w0 := by push_cast at heq; linarith
      rw [← hp, map_add, succ_nsmul, map_add]
      exact add_le_add (h2 e1) (hlead p.2 hb e2)
    · rw [pow_succ, coeff_mul, Finset.sum_eq_single (m • e0, e0)]
      · rw [ih2, ← pow_succ]
      · rintro ⟨a, b⟩ hp hne
        by_contra hprod
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have ha := left_ne_zero_of_mul hprod
        have hb := right_ne_zero_of_mul hprod
        obtain ⟨h1, h2⟩ := ih1 a ha
        have h3 := hmin b hb
        have hwsum : exponentWeight w a + exponentWeight w b = (m + 1) * w0 := by
          rw [← exponentWeight_add]
          simp only at hp
          rw [hp, goodWeierstrass_exponentWeight_nsmul, hw0]
          push_cast
          ring
        have e1 : exponentWeight w a = m * w0 := by linarith
        have e2 : exponentWeight w b = w0 := by linarith
        have s1 := h2 e1
        have s2 := hlead b hb e2
        have hsum : ord.toSyn a + ord.toSyn b = ord.toSyn (m • e0) + ord.toSyn e0 := by
          simp only at hp
          rw [← map_add, ← map_add, hp, succ_nsmul]
        have ea : ord.toSyn a = ord.toSyn (m • e0) := by
          by_contra hlt
          have hlt' := lt_of_le_of_ne s1 hlt
          have := add_lt_add_of_lt_of_le hlt' s2
          rw [hsum] at this
          exact lt_irrefl _ this
        have eb : ord.toSyn b = ord.toSyn e0 := by
          rw [ea] at hsum
          exact add_left_cancel hsum
        exact hne (Prod.ext (ord.toSyn.injective ea) (ord.toSyn.injective eb))
      · intro h'
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by rw [succ_nsmul])) h'

private theorem goodWeierstrass_constM_ge : (20000 : ℝ) ≤ P.constM := by
  have hρ : 1 ≤ g.c 1 / g.c (Fin.last (n + 1)) := by
    rw [le_div_iff₀ (g.pos _), one_mul]
    exact g.strictAnti.antitone (Fin.le_last _)
  have hk := gaugeKappa_pos (n + 2 - 1)
  have hk1 : gaugeKappa (n + 2 - 1) ≤ 1 := by
    unfold gaugeKappa
    have : (1 / 6 : ℝ) ^ (n + 2 - 1 - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    have : (2 : ℕ) ≤ n + 2 := by omega
    exact_mod_cast this
  have hB : 1 ≤ gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
    unfold gaugeBstar gaugeC0
    rw [le_div_iff₀ hk]
    have := mul_le_mul hn hρ (by norm_num) (by linarith)
    nlinarith
  have hL : 1 ≤ gaugeLn (n + 2) := by
    unfold gaugeLn gaugeL
    have : (1 : ℝ) ≤ (2 * 100) ^ ((n + 2) ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith
  unfold constM gaugeM
  have h0 : (0 : ℝ) ≤ 10 ^ 5 * ((n + 2 : ℕ) : ℝ) := by positivity
  calc (20000 : ℝ) ≤ 10 ^ 5 * ((n + 2 : ℕ) : ℝ) * 1 * 1 := by norm_num; linarith
    _ ≤ 10 ^ 5 * ((n + 2 : ℕ) : ℝ) * gaugeLn (n + 2) *
          gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
        gcongr

private theorem goodWeierstrass_ubar_le_value {V : Centre (Fin (n + 2)) S.k} (hV : S.Dominates V)
    (h : S.Ser) : S.ubar h ≤ V.value h :=
  iSup₂_le fun a ha => V.le_value (hV a a.2 ha)

private theorem goodWeierstrass_ubar_pow (hw : ∀ i, 0 < S.centre.w i) (h : S.Ser) :
    ∀ m : ℕ, (m : ℝ≥0∞) * S.ubar h ≤ S.ubar (h ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ]
    refine le_trans ?_ (S.ubar_add_ubar_le_ubar_mul hw _ _)
    push_cast
    rw [add_mul, one_mul]
    gcongr
    exact goodWeierstrass_ubar_pow hw h m

theorem HypZ.exists_weierstrassData (h : HypZ P sc pr ep0) :
    Nonempty (WeierstrassData P sc pr ep0) := by
  classical
  obtain ⟨Q, j0, ga, ord, φ, hφ, hj0, hlow, hsmall, hcoeffQ, hval, hlead, hubarQ⟩ :=
    h.conditionBPrime
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.numbers
  have hw := h.weights_pos
  have hR : 0 < S.maxWeight := by linarith
  have hdel : gaugeDelta = 1 / 10000 := rfl
  have hXd := sc.Xs_le_delta
  rw [hdel] at hXd
  have hM := goodWeierstrass_constM_ge (P := P)
  have hj0r : (1 : ℝ) ≤ j0 := by exact_mod_cast hj0
  have hga0 : (0 : ℝ) ≤ ga.degree := Nat.cast_nonneg _
  have hgad : (ga.degree : ℝ) ≤ j0 / 10000 := by
    have h1 : 2 * (j0 : ℝ) / P.constM ≤ j0 / 10000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hZ1 : 0 ≤ sc.Z1 := by linarith
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hcoeffQ
  have hQfin : S.ubar Q ≠ ⊤ := S.ubar_ne_top hQ0
  have hsumb : 0 ≤ ∑ i, (ga i : ℝ) * P.b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (P.b_pos i).le
  have hu_gt : (j0 : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i + sc.Z1 * ga.degree <
      (S.ubar Q).toReal := by
    have hB0 : 0 ≤ (j0 : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (ga i : ℝ) * P.b i +
        sc.Z1 * ga.degree := by
      have : 0 ≤ S.maxWeight - sc.Xs := by linarith
      have : 0 ≤ sc.Z1 * ga.degree := mul_nonneg hZ1 hga0
      have : 0 ≤ (j0 : ℝ) * (S.maxWeight - sc.Xs) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact (ENNReal.ofReal_lt_iff_lt_toReal hB0 hQfin).1 hubarQ
  have hu_low : (j0 : ℝ) * S.maxWeight * (1 - 1 / 10000) < (S.ubar Q).toReal := by
    have h1 : (j0 : ℝ) * S.maxWeight * (1 - 1 / 10000) ≤ (j0 : ℝ) * (S.maxWeight - sc.Xs) := by
      have := mul_le_mul_of_nonneg_left hXd (show (0 : ℝ) ≤ j0 by linarith)
      nlinarith
    have : 0 ≤ sc.Z1 * ga.degree := mul_nonneg hZ1 hga0
    linarith
  have hV0 : S.Dominates pr.V0 := P.dominates_centreVCap pr.c0 pr.constantCoeff_c0 pr.dominates
  have hu_up : (S.ubar Q).toReal ≤ S.maxWeight * (j0 + ga.degree) := by
    have h1 : S.ubar Q ≤ pr.V0.value Q := goodWeierstrass_ubar_le_value hV0 Q
    have hφ0 : ∀ i, φ (pr.V0.Y i) = X i := hφ
    rw [pr.V0.value_eq_iInf hφ0] at h1
    have h2 := h1.trans (iInf₂_le (Finsupp.cons j0 ga) hcoeffQ)
    have hwt0 : 0 ≤ exponentWeight pr.V0.w (Finsupp.cons j0 ga) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pr.V0.nonneg i)
    have hwt : exponentWeight pr.V0.w (Finsupp.cons j0 ga) ≤ S.maxWeight * (j0 + ga.degree) := by
      have hs : ∑ i, (ga i : ℝ) * min (P.b i + pr.Za) S.maxWeight ≤
          ∑ i, (ga i : ℝ) * S.maxWeight :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      rw [← Finset.sum_mul] at hs
      rw [exponentWeight, Fin.sum_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ, ScalePair.V0, centreVCap, splitCentre,
        Fin.cons_zero, Fin.cons_succ]
      rw [Finsupp.degree_eq_sum]
      push_cast
      linarith
    have h3 := (ENNReal.toReal_le_toReal hQfin ENNReal.ofReal_ne_top).2 h2
    rw [ENNReal.toReal_ofReal hwt0] at h3
    linarith

  set Dd := hasseDeriv (Finsupp.cons 0 ga) (φ Q) with hDd
  set Qt := φ.symm Dd with hQt
  have hψ : ∀ i, φ.symm (X i) = pr.V1.Y i := fun i => by
    rw [AlgEquiv.symm_apply_eq]
    exact (hφ i).symm
  have hμdeg : ((Finsupp.cons 0 ga : Fin (n + 2) →₀ ℕ).degree : ℝ) = ga.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp
  have hH := S.ubar_le_ubar_hasseDeriv pr.V1.isParameters φ.symm hψ (Finsupp.cons 0 ga) Q
  rw [AlgEquiv.symm_symm, hμdeg] at hH
  have hDcoeff : coeff (Finsupp.single 0 j0) Dd = coeff (Finsupp.cons j0 ga) (φ Q) := by
    rw [hDd, coeff_hasseDeriv]
    have e1 : Finsupp.single 0 j0 + Finsupp.cons 0 ga = Finsupp.cons j0 ga := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Finsupp.single_apply, (Fin.succ_ne_zero i).symm]
    rw [e1]
    have e2 : ∏ s ∈ (Finsupp.cons 0 ga : Fin (n + 2) →₀ ℕ).support,
        (((Finsupp.single 0 j0 : Fin (n + 2) →₀ ℕ) s + (Finsupp.cons 0 ga : Fin (n + 2) →₀ ℕ) s).choose
          ((Finsupp.cons 0 ga : Fin (n + 2) →₀ ℕ) s) : S.k) = 1 := by
      refine Finset.prod_eq_one fun s hs => ?_
      have hs0 : s ≠ 0 := by
        rintro rfl
        simp at hs
      rw [Finsupp.single_apply, if_neg (Ne.symm hs0), zero_add, Nat.choose_self, Nat.cast_one]
    rw [e2, one_mul]

  have hRg : 0 ≤ S.maxWeight * ga.degree := mul_nonneg hR.le hga0
  have hQt1 : ENNReal.ofReal ((S.ubar Q).toReal - S.maxWeight * ga.degree) ≤ S.ubar Qt := by
    rw [ENNReal.ofReal_sub _ hRg, ENNReal.ofReal_toReal hQfin, tsub_le_iff_right]
    exact hH
  have hlineQt : weierstrassPrep_line Qt = weierstrassPrep_line Dd := by
    rw [hQt]
    apply weierstrassPrep_line_algEquiv
    intro i
    rw [hψ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [ScalePair.V1, splitCentre, Fin.cons_zero]
      rw [map_sub, weierstrassPrep_line_tailEmb, pr.constantCoeff_c0, map_zero, sub_zero]
    · simp only [ScalePair.V1, splitCentre, Fin.cons_succ]
      have e : (X i.succ : S.Ser) = tailEmb S.k (n + 1) (X i) := by
        simp [tailEmb, MvPowerSeries.rename_X]
      rw [e, weierstrassPrep_line_tailEmb, weierstrassPrep_line_tailEmb, constantCoeff_X,
        mem_seriesMaximalIdeal.1 (P.Xp_isParameters.mem_maximalIdeal i)]
  have hQt0 : coeff (Finsupp.single 0 j0) Qt ≠ 0 := by
    rw [← weierstrassPrep_coeff_line, hlineQt, weierstrassPrep_coeff_line, hDcoeff]
    exact hcoeffQ
  have hQtne : Qt ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQt0
    exact hQt0 rfl
  have hQtfin : S.ubar Qt ≠ ⊤ := S.ubar_ne_top hQtne
  have hut_ge : (S.ubar Q).toReal - S.maxWeight * ga.degree ≤ (S.ubar Qt).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hQtfin).1 hQt1
  have hRγ : S.maxWeight * ga.degree ≤ S.maxWeight * (j0 / 10000) :=
    mul_le_mul_of_nonneg_left hgad hR.le
  have hjR : 0 < (j0 : ℝ) * S.maxWeight := by positivity
  have hut_low : (j0 : ℝ) * S.maxWeight * (1 - 2 / 10000) ≤ (S.ubar Q).toReal - S.maxWeight * ga.degree := by
    have : S.maxWeight * (j0 / 10000) = (j0 : ℝ) * S.maxWeight / 10000 := by ring
    linarith
  have hut_pos : 0 < (S.ubar Qt).toReal := by nlinarith
  have hu2 : (S.ubar Q).toReal ≤ (j0 : ℝ) * S.maxWeight * (1 + 1 / 10000) := by
    have : S.maxWeight * (j0 + ga.degree) ≤ S.maxWeight * (j0 + j0 / 10000) :=
      mul_le_mul_of_nonneg_left (by linarith) hR.le
    nlinarith

  obtain ⟨N', hN'1, hN'2⟩ : ∃ N' : ℕ, (100000 : ℝ) * (S.ubar Q).toReal ≤ N' * (S.ubar Qt).toReal ∧
      (N' : ℝ) ≤ 100000 * (1 + 4 / 10000) := by
    refine ⟨⌈(100000 : ℝ) * (S.ubar Q).toReal / (S.ubar Qt).toReal⌉₊, ?_, ?_⟩
    · have := Nat.le_ceil ((100000 : ℝ) * (S.ubar Q).toReal / (S.ubar Qt).toReal)
      rwa [div_le_iff₀ hut_pos] at this
    · have h1 := Nat.ceil_lt_add_one (show 0 ≤ (100000 : ℝ) * (S.ubar Q).toReal / (S.ubar Qt).toReal by
        positivity)
      have h2 : (100000 : ℝ) * (S.ubar Q).toReal / (S.ubar Qt).toReal ≤ 100000 * (1 + 4 / 10000) - 1 := by
        rw [div_le_iff₀ hut_pos]
        have h3 : ((100000 : ℝ) * (1 + 4 / 10000) - 1) * ((j0 : ℝ) * S.maxWeight * (1 - 2 / 10000)) ≤
            ((100000 : ℝ) * (1 + 4 / 10000) - 1) * (S.ubar Qt).toReal :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        nlinarith
      linarith

  have hwe0 : ∀ e, 0 ≤ exponentWeight (P.om1 sc.Z1 sc.Xs) e := fun e =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sc.om1_nonneg i)
  have hmin : ∀ e, coeff e (φ Q) ≠ 0 →
      exponentWeight (P.om1 sc.Z1 sc.Xs) (Finsupp.cons j0 ga) ≤ exponentWeight (P.om1 sc.Z1 sc.Xs) e := by
    intro e he
    have h1 := hval
    rw [pr.V1.value_eq_iInf hφ] at h1
    have h2 : ENNReal.ofReal (exponentWeight (P.om1 sc.Z1 sc.Xs) (Finsupp.cons j0 ga)) ≤
        ENNReal.ofReal (exponentWeight pr.V1.w e) := h1 ▸ iInf₂_le e he
    exact (ENNReal.ofReal_le_ofReal_iff (hwe0 e)).1 h2
  obtain ⟨-, hcN⟩ := goodWeierstrass_coeff_pow_lead ord (P.om1 sc.Z1 sc.Xs) (φ Q) (Finsupp.cons j0 ga)
    _ rfl hmin hlead 100000
  have hLne : weierstrassPrep_line Dd ≠ 0 := by
    intro h0
    apply hQt0
    rw [← weierstrassPrep_coeff_line, hlineQt, h0, map_zero]
  have hcj0 : PowerSeries.coeff j0 (weierstrassPrep_line Dd) ≠ 0 := by
    rw [weierstrassPrep_coeff_line, hDcoeff]
    exact hcoeffQ
  have hs_le : (weierstrassPrep_line Dd).order.toNat ≤ j0 :=
    ENat.toNat_le_of_le_natCast (PowerSeries.order_le j0 hcj0)
  have hκ : PowerSeries.coeff ((weierstrassPrep_line Dd).order.toNat * N')
      (weierstrassPrep_line Dd ^ N') ≠ 0 := by
    have e := PowerSeries.X_pow_order_mul_divXPowOrder (f := weierstrassPrep_line Dd)
    have e' : weierstrassPrep_line Dd ^ N' =
        PowerSeries.X ^ ((weierstrassPrep_line Dd).order.toNat * N') *
          (PowerSeries.divXPowOrder (weierstrassPrep_line Dd)) ^ N' := by
      rw [pow_mul, ← mul_pow, e]
    rw [e', PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_divXPowOrder]
    exact pow_ne_zero _ (PowerSeries.coeff_order hLne)

  haveI := goodWeierstrass_infinite (k := S.k)
  obtain ⟨gk, hgk⟩ := Infinite.exists_notMem_finset
    ({-(PowerSeries.coeff ((weierstrassPrep_line Dd).order.toNat * N')
        (weierstrassPrep_line Q ^ 100000)) /
        PowerSeries.coeff ((weierstrassPrep_line Dd).order.toNat * N') (weierstrassPrep_line Dd ^ N'),
      -(coeff (Finsupp.cons j0 ga) (φ Q) ^ 100000) /
        coeff ((100000 : ℕ) • Finsupp.cons j0 ga) (Dd ^ N')} : Finset S.k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hgk
  obtain ⟨hg1, hg2⟩ := hgk
  have hφC : φ (MvPowerSeries.C gk) = MvPowerSeries.C gk := by
    have h1 := φ.commutes gk
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hφQt : φ Qt = Dd := by rw [hQt, AlgEquiv.apply_symm_apply]
  have hlineC : weierstrassPrep_line (MvPowerSeries.C gk : S.Ser) = PowerSeries.C gk := by
    have e : (MvPowerSeries.C gk : S.Ser) = tailEmb S.k (n + 1) (MvPowerSeries.C gk) := by
      simp [tailEmb]
    rw [e, weierstrassPrep_line_tailEmb, constantCoeff_C]
  set Qplus := Q ^ 100000 + MvPowerSeries.C gk * Qt ^ N' with hQplus
  have hcoeffL : coeff (Finsupp.single 0 ((weierstrassPrep_line Dd).order.toNat * N')) Qplus ≠ 0 := by
    rw [← weierstrassPrep_coeff_line, hQplus, map_add, map_pow, map_mul, map_pow, hlineC, hlineQt,
      map_add, PowerSeries.coeff_C_mul]
    intro h0
    apply hg1
    rw [eq_div_iff hκ]
    linear_combination h0
  have hcons : Finsupp.cons (100000 * j0) ((100000 : ℕ) • ga) = (100000 : ℕ) • Finsupp.cons j0 ga := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  have hcoeffP : coeff (Finsupp.cons (100000 * j0) ((100000 : ℕ) • ga)) (φ Qplus) ≠ 0 := by
    rw [hcons, hQplus, map_add, map_pow, map_mul, map_pow, hφC, hφQt, map_add, coeff_C_mul, hcN]
    intro h0
    by_cases hd2 : coeff ((100000 : ℕ) • Finsupp.cons j0 ga) (Dd ^ N') = 0
    · rw [hd2, mul_zero, add_zero] at h0
      exact pow_ne_zero _ hcoeffQ h0
    · apply hg2
      rw [eq_div_iff hd2]
      linear_combination h0
  obtain ⟨U, W, hU, hW, hWdeg, hQeq⟩ := weierstrassPrep_exists pr.c0 pr.constantCoeff_c0 Qplus _ hcoeffL

  have hQ_eq : S.ubar Q = ENNReal.ofReal (S.ubar Q).toReal := (ENNReal.ofReal_toReal hQfin).symm
  have hQt_eq : S.ubar Qt = ENNReal.ofReal (S.ubar Qt).toReal := (ENNReal.ofReal_toReal hQtfin).symm
  have hu0 : 0 ≤ (S.ubar Q).toReal := ENNReal.toReal_nonneg
  have hubP : ENNReal.ofReal (((100000 : ℕ) : ℝ) * (S.ubar Q).toReal) ≤ S.ubar Qplus := by
    have h1 : ENNReal.ofReal (((100000 : ℕ) : ℝ) * (S.ubar Q).toReal) ≤ S.ubar (Q ^ 100000) := by
      refine le_trans (le_of_eq ?_) (goodWeierstrass_ubar_pow hw Q 100000)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← hQ_eq]
    have h2 : ENNReal.ofReal (((100000 : ℕ) : ℝ) * (S.ubar Q).toReal) ≤
        S.ubar (MvPowerSeries.C gk * Qt ^ N') := by
      refine le_trans ?_ ((le_add_self).trans (S.ubar_add_ubar_le_ubar_mul hw _ _))
      refine le_trans ?_ (goodWeierstrass_ubar_pow hw Qt N')
      rw [hQt_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    exact (le_min h1 h2).trans (S.min_ubar_le_ubar_add hw _ _)
  have hubW : ENNReal.ofReal (((100000 : ℕ) : ℝ) * (S.ubar Q).toReal) ≤
      S.ubar (rootPolySeries S pr.c0 W) := by
    have hubP' := hubP
    rw [hQeq] at hubP'
    rw [← rootPolySeries_ubar_unit_mul S U (rootPolySeries S pr.c0 W) hU]
    exact hubP'
  have hWdeg' : (W.natDegree : ℝ) ≤ N' * j0 := by
    have : W.natDegree ≤ N' * j0 := hWdeg.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hs_le)
    exact_mod_cast this
  have hN'j : (N' : ℝ) * j0 ≤ 100000 * (1 + 4 / 10000) * j0 :=
    mul_le_mul_of_nonneg_right hN'2 (by linarith)
  refine ⟨⟨Q, j0, ga, hj0, hlow, hsmall, hubarQ, 100000, by norm_num,
    ((100000 : ℕ) : ℝ) * (S.ubar Q).toReal, rfl, Qt, ?_, hQt0, W, hW, Qplus, U, hU, hQeq, hubP,
    ⟨φ, hφ, hcoeffP⟩, hubW, ?_, ?_, P.weierstrassPrep_ord_ge _ pr.c0 pr.constantCoeff_c0 W _ hubW,
    ?_, ?_⟩⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hQt1
    rw [hdel]
    linarith
  · rw [hdel]
    push_cast
    linarith
  · push_cast
    have := mul_le_mul_of_nonneg_left hu2 (show (0 : ℝ) ≤ 100000 by norm_num)
    linarith
  · rw [hdel, le_div_iff₀ hR]
    push_cast
    linarith
  · rw [hdel]
    have h1 : ((100000 : ℕ) : ℝ) * j0 * (1 - 1 / 10000) ≤
        ((100000 : ℕ) : ℝ) * (S.ubar Q).toReal / S.maxWeight := by
      rw [le_div_iff₀ hR]
      push_cast
      linarith
    push_cast at h1 ⊢
    linarith

theorem WeierstrassData.profile (h : HypZ P sc pr ep0) (D : WeierstrassData P sc pr ep0)
    {F : Type u} [Field F] [Algebra (MvPowerSeries (Fin (n + 1)) S.k) F] (nuHat : RealValuation F)
    (hnuHat : (P.rootSetting (P.zPrime ep0) pr.c0).IsNuExtension nuHat)
    (th : Fin D.W.natDegree → F)
    (hth : D.W.map (algebraMap _ F) = ∏ a, (Polynomial.X - Polynomial.C (th a))) :
    (∀ t : ℝ, 0 < t → rootProfile nuHat th t <
      ((D.a - (D.N * D.j0 : ℕ) * (S.maxWeight - sc.Xs - t) : ℝ) : WithTop ℝ)) ∧
    ((D.a - (D.N * D.j0 : ℕ) * sc.Xs : ℝ) : WithTop ℝ) ≤ rootProfile nuHat th S.maxWeight ∧
    98 / 100 * ((D.N * D.j0 : ℕ) : ℝ) ≤ (nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card ∧
    (D.W.natDegree : ℝ) - (nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card ≤
      3 / 100 * (nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card ∧
    rootProfile nuHat th (S.maxWeight - 100 * sc.Xs) +
        ((100 * D.W.natDegree * sc.Xs : ℝ) : WithTop ℝ) <
      ((D.a + 2 * (D.N * D.j0 : ℕ) * sc.Xs : ℝ) : WithTop ℝ) ∧
    (∑ a ∈ (nearRoots nuHat th (S.maxWeight - 100 * sc.Xs))ᶜ, nuHat (th a)) +
        (((nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card * S.maxWeight : ℝ) : WithTop ℝ) <
      ((D.a + 2 * (D.N * D.j0 : ℕ) * sc.Xs : ℝ) : WithTop ℝ) ∧
    (∑ a ∈ (nearRoots nuHat th (S.maxWeight - 100 * sc.Xs))ᶜ, nuHat (th a)) +
        (((nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card *
          (S.maxWeight - 3 * sc.Xs) : ℝ) : WithTop ℝ) ≤ ((D.a : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.numbers
  obtain ⟨-, -, -, -, -, -, -, s8, -⟩ := P.rootSetting_spec (P.zPrime ep0) pr.c0
  have hR : 0 < S.maxWeight := by linarith
  have hZp : ((P.zPrime ep0 : ℝ≥0) : ℝ) = (P.Z0 : ℝ) - ep0 := by
    simp only [zPrime]
    exact Real.coe_toNNReal _ (by linarith)
  have hext : ∀ s, nuHat (algebraMap _ F s) = centreValuation (P.vZ (P.zPrime ep0)) s := fun s => by
    rw [hnuHat s, s8]
  have hcomp : D.W.comp (Polynomial.X + Polynomial.C 0) = D.W := by simp
  have hG : ∀ t : ℝ, rootProfile nuHat th t =
      rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 t D.W := by
    intro t
    rw [← rootGaussValue_map (algebraMap _ F) _ nuHat hext 0 t D.W, map_zero, hth,
      rootGaussValue_prod_X_sub_C]
    simp [rootProfile]
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.N_pos
  have hj01 : (1 : ℝ) ≤ D.j0 := by exact_mod_cast D.j0_pos
  have hjr : (((D.N * D.j0 : ℕ) : ℝ)) = (D.N : ℝ) * D.j0 := by push_cast; ring
  have hjr1 : (1 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := by rw [hjr]; nlinarith
  have hdel : gaugeDelta = 1 / 10000 := rfl
  have ha_pos : 0 < D.a := by
    have h1 := D.a_ge
    rw [hdel] at h1
    have h2 : 0 < D.a / S.maxWeight := by nlinarith
    exact (div_pos_iff_of_pos_right hR).1 h2

  have hW2 : ∀ t : ℝ, 0 ≤ t → rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 t D.W ≤
      (((((D.N * D.j0 : ℕ) : ℝ) * t + ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0)) : ℝ) :
        WithTop ℝ) := by
    intro t ht
    have hω : ∀ i, 0 ≤ (Fin.cons t (fun i => P.b i + ((P.zPrime ep0 : ℝ≥0) : ℝ)) :
        Fin (n + 2) → ℝ) i := by
      intro i
      refine Fin.cases ht (fun i => ?_) i
      simp only [Fin.cons_succ]
      exact add_nonneg (P.b_pos i).le (P.zPrime ep0).2
    obtain ⟨φ, hφ, hcoeff⟩ := D.coeff_Qplus
    have hφC : ∀ i, φ ((P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).Y i) = X i := hφ
    have hwt : exponentWeight (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).w
        (Finsupp.cons (D.N * D.j0) (D.N • D.ga)) =
        ((D.N * D.j0 : ℕ) : ℝ) * t + ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0) := by
      simp [exponentWeight, Fin.sum_univ_succ, splitCentre]
    have hwt0 : 0 ≤ ((D.N * D.j0 : ℕ) : ℝ) * t +
        ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0) := by
      rw [← hwt]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hω i)
    have h1 : (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).value D.Qplus ≤
        ENNReal.ofReal (exponentWeight (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).w
          (Finsupp.cons (D.N * D.j0) (D.N • D.ga))) := by
      rw [(P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).value_eq_iInf hφC]
      exact iInf₂_le (Finsupp.cons (D.N * D.j0) (D.N • D.ga)) hcoeff
    rw [hwt] at h1
    have h2 : centreValuation (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω) D.Qplus ≤
        (((((D.N * D.j0 : ℕ) : ℝ) * t + ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0)) : ℝ) :
          WithTop ℝ) := by
      rw [centreValuation_apply, ← goodWeierstrass_toWithTop_ofReal hwt0]
      exact centreValuation_toWithTop_monotone h1
    have h3 : rootGaussValue (centreValuation (P.vZ (P.zPrime ep0))) 0 t D.W ≤
        centreValuation (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω)
          (rootPolySeries S pr.c0 D.W) := by
      unfold rootPolySeries
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine AddValuation.map_le_sum _ fun i hi => ?_
      rw [AddValuation.map_mul, AddValuation.map_pow]
      have hi' : i ∈ (D.W.comp (Polynomial.X + Polynomial.C 0)).support := by rw [hcomp]; exact hi
      unfold rootGaussValue
      refine le_trans (Finset.inf_le hi') ?_
      rw [hcomp]
      refine add_le_add ?_ ?_
      · rw [centreValuation_apply, centreValuation_apply]
        exact centreValuation_toWithTop_monotone
          (goodWeierstrass_value_embA pr.c0 pr.constantCoeff_c0 _ hω (P.vZ (P.zPrime ep0))
            (fun i => rfl) (fun i => by simp [vZ]) _)
      · have hY0 : ((t : ℝ) : WithTop ℝ) ≤ centreValuation
            (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω) (X 0 - S.embA pr.c0) := by
          have := (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω).value_Y_ge 0
          rw [centreValuation_apply]
          refine le_trans ?_ (centreValuation_toWithTop_monotone this)
          simpa [splitCentre] using goodWeierstrass_coe_le_toWithTop t
        calc ((((i : ℕ) : ℝ) * t : ℝ) : WithTop ℝ) = i • ((t : ℝ) : WithTop ℝ) := by
              rw [← WithTop.coe_nsmul, nsmul_eq_mul]
          _ ≤ i • centreValuation (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω)
                (X 0 - S.embA pr.c0) := nsmul_le_nsmul_right hY0 i
    have h4 : centreValuation (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω)
        (rootPolySeries S pr.c0 D.W) ≤
        centreValuation (P.splitCentre pr.c0 pr.constantCoeff_c0 _ hω) D.Qplus := by
      rw [D.Qplus_eq, AddValuation.map_mul]
      exact le_add_of_nonneg_left (goodWeierstrass_centreValuation_nonneg _ _)
    exact h3.trans (h4.trans h2)

  have hmb : ∃ i0, P.b i0 = ⨅ i, P.b i := exists_eq_ciInf_of_finite
  obtain ⟨i0, hi0⟩ := hmb
  have hmb_pos : 0 < ⨅ i, P.b i := hi0 ▸ P.b_pos i0
  have hmb_le : ∀ i, (⨅ i, P.b i) ≤ P.b i := fun i => ciInf_le (Finite.bddBelow_range _) i
  set f := 2 * ep0 / (⨅ i, P.b i) with hf
  have hf0 : 0 ≤ f := div_nonneg (by linarith [h.ep0_pos]) hmb_pos.le
  have hfm : f * (⨅ i, P.b i) = 2 * ep0 := div_mul_cancel₀ _ hmb_pos.ne'
  have hXd := sc.Xs_le_delta
  rw [hdel] at hXd
  have hf1 : f ≤ sc.Xs / (2 * S.maxWeight) := n8
  have hfle : f ≤ 1 := by
    refine hf1.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hZa := h.Za_lt
  have hZa0 : (0 : ℝ) ≤ pr.Za := pr.Za.2
  have hW3 : ∀ i : ℕ, ((D.a - ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs - i * S.maxWeight : ℝ) : WithTop ℝ) ≤
      centreValuation (P.vZ (P.zPrime ep0)) (D.W.coeff i) := by
    intro i
    have hmem : rootPolySeries S pr.c0 D.W ∈
        (P.centreV pr.Za pr.c0 pr.constantCoeff_c0).ideal D.a :=
      goodWeierstrass_mem_of_dominates pr.dominates D.ubar_W
    have hci := weierstrassPrep_coeff_mem (P.centreV pr.Za pr.c0 pr.constantCoeff_c0)
      (P.vZ pr.Za) pr.constantCoeff_c0 rfl (fun i => by simp [centreV, splitCentre, vZ]) i D.W D.a
      hmem
    have hw0 : (P.centreV pr.Za pr.c0 pr.constantCoeff_c0).w 0 = S.maxWeight := by
      simp [centreV, splitCentre]
    rw [hw0] at hci
    have hval := weierstrassPrep_value_ge_of_mem (P.vZ pr.Za) (P.vZ (P.zPrime ep0)) rfl
      (e := 1 - f) (by linarith) (fun s => by
        simp only [vZ]
        have h1 : f * (⨅ i, P.b i) ≤ f * (P.b s + pr.Za) :=
          mul_le_mul_of_nonneg_left (by linarith [hmb_le s]) hf0
        rw [hZp]
        nlinarith) hci
    have hkey : D.a - ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs - i * S.maxWeight ≤
        (1 - f) * (D.a - i * S.maxWeight) := by
      have hiR : 0 ≤ (i : ℝ) * S.maxWeight := mul_nonneg (Nat.cast_nonneg _) hR.le
      have k1 : f * (D.a - i * S.maxWeight) ≤ f * D.a :=
        mul_le_mul_of_nonneg_left (by linarith) hf0
      have k2 : f * D.a ≤ sc.Xs / (2 * S.maxWeight) * D.a :=
        mul_le_mul_of_nonneg_right hf1 ha_pos.le
      have ha2 : D.a ≤ 2 * ((D.N * D.j0 : ℕ) : ℝ) * S.maxWeight := by
        rw [hjr]; linarith [D.a_le]
      have k3 : sc.Xs / (2 * S.maxWeight) * D.a ≤
          sc.Xs / (2 * S.maxWeight) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * S.maxWeight) :=
        mul_le_mul_of_nonneg_left ha2 (div_nonneg n5.le (by positivity))
      have k4 : sc.Xs / (2 * S.maxWeight) * (2 * ((D.N * D.j0 : ℕ) : ℝ) * S.maxWeight) =
          ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs := by
        field_simp
      nlinarith
    rw [centreValuation_apply]
    refine le_trans (WithTop.coe_le_coe.2 hkey) ?_
    exact (goodWeierstrass_coe_le_toWithTop _).trans (centreValuation_toWithTop_monotone hval)

  have hjX : 0 ≤ ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs := mul_nonneg (Nat.cast_nonneg _) n5.le
  have hkey2 : ((D.N * D.j0 : ℕ) : ℝ) * (S.maxWeight - sc.Xs) +
      ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0) < D.a := by
    have hu_ne : S.ubar D.Q ≠ ⊤ := by
      intro h'
      have := D.a_eq
      rw [h', ENNReal.toReal_top, mul_zero] at this
      linarith
    have hB : (D.j0 : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (D.ga i : ℝ) * P.b i +
        sc.Z1 * D.ga.degree < (S.ubar D.Q).toReal := by
      have hQ := D.ubar_Q
      rcases lt_or_ge ((D.j0 : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (D.ga i : ℝ) * P.b i +
          sc.Z1 * D.ga.degree) 0 with hneg | hnn
      · have : 0 ≤ (S.ubar D.Q).toReal := ENNReal.toReal_nonneg
        linarith
      · exact (ENNReal.ofReal_lt_iff_lt_toReal hnn hu_ne).1 hQ
    have hsum : ∑ i, ((D.N : ℝ) * D.ga i) * (P.b i + P.zPrime ep0) =
        D.N * ∑ i, (D.ga i : ℝ) * P.b i + D.N * (P.zPrime ep0 : ℝ) * D.ga.degree := by
      rw [Finsupp.degree_eq_sum]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hdeg0 : (0 : ℝ) ≤ D.ga.degree := Nat.cast_nonneg _
    have hZ1 : (P.zPrime ep0 : ℝ) ≤ sc.Z1 := by rw [hZp]; exact n4
    have h1 : (D.N : ℝ) * ((D.j0 : ℝ) * (S.maxWeight - sc.Xs) + ∑ i, (D.ga i : ℝ) * P.b i +
        sc.Z1 * D.ga.degree) < D.N * (S.ubar D.Q).toReal :=
      mul_lt_mul_of_pos_left hB (by linarith)
    have h2 : (D.N : ℝ) * ((P.zPrime ep0 : ℝ) * D.ga.degree) ≤ D.N * (sc.Z1 * D.ga.degree) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ1 hdeg0) (by linarith)
    rw [hsum, hjr, D.a_eq]
    linarith
  have hc1 : ∀ t : ℝ, 0 < t → rootProfile nuHat th t <
      ((D.a - (D.N * D.j0 : ℕ) * (S.maxWeight - sc.Xs - t) : ℝ) : WithTop ℝ) := by
    intro t ht
    rw [hG t]
    refine lt_of_le_of_lt (hW2 t ht.le) (WithTop.coe_lt_coe.2 ?_)
    linarith
  have hc2 : ((D.a - (D.N * D.j0 : ℕ) * sc.Xs : ℝ) : WithTop ℝ) ≤
      rootProfile nuHat th S.maxWeight := by
    rw [hG, le_rootGaussValue_iff]
    intro i
    rw [hcomp]
    exact hW3 i
  obtain ⟨u, hu⟩ : ∃ u : Fin D.W.natDegree → ℝ, ∀ a, u a = (nuHat (th a)).untopD S.maxWeight :=
    ⟨_, fun a => rfl⟩
  have hmin : ∀ a, ∀ t ≤ S.maxWeight, min (nuHat (th a)) (t : WithTop ℝ) =
      ((min (u a) t : ℝ) : WithTop ℝ) := by
    intro a t ht
    rw [hu]
    exact goodWeierstrass_min_coe _ ht
  have hprof : ∀ t ≤ S.maxWeight, rootProfile nuHat th t = ((∑ a, min (u a) t : ℝ) : WithTop ℝ) := by
    intro t ht
    rw [rootProfile, Finset.sum_congr rfl fun a _ => hmin a t ht, WithTop.coe_sum]
  have ht1R : S.maxWeight - 100 * sc.Xs ≤ S.maxWeight := by linarith
  obtain ⟨near, hnear_def⟩ : ∃ s, s = nearRoots nuHat th (S.maxWeight - 100 * sc.Xs) := ⟨_, rfl⟩
  rw [← hnear_def]
  have hmemN : ∀ a, a ∈ near ↔ S.maxWeight - 100 * sc.Xs < u a := by
    intro a
    rw [hnear_def]
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hu]
    generalize nuHat (th a) = v
    induction v using WithTop.recTopCoe with
    | top => simp only [WithTop.untopD_top, WithTop.coe_lt_top, true_iff]; linarith
    | coe x => simp only [WithTop.untopD_coe, WithTop.coe_lt_coe]
  have hfarv : ∀ a, a ∉ near → nuHat (th a) = ((u a : ℝ) : WithTop ℝ) := by
    intro a ha
    rw [hnear_def] at ha
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    rw [hu]
    generalize nuHat (th a) = v at ha ⊢
    induction v using WithTop.recTopCoe with
    | top => exact absurd ha (not_le.2 (WithTop.coe_lt_top _))
    | coe x => simp
  have hL : ∑ a ∈ nearᶜ, nuHat (th a) = ((∑ a ∈ nearᶜ, u a : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_sum]
    exact Finset.sum_congr rfl fun a ha => hfarv a (Finset.mem_compl.1 ha)
  have hA : ∑ a, min (u a) (S.maxWeight - 100 * sc.Xs) <
      D.a - 99 * (((D.N * D.j0 : ℕ) : ℝ) * sc.Xs) := by
    have := hc1 (S.maxWeight - 100 * sc.Xs) n6
    rw [hprof _ ht1R, WithTop.coe_lt_coe] at this
    linarith
  have hB : D.a - ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs ≤ ∑ a, min (u a) S.maxWeight := by
    have := hc2
    rw [hprof _ le_rfl, WithTop.coe_le_coe] at this
    exact this
  have hC : ∑ a, min (u a) S.maxWeight - ∑ a, min (u a) (S.maxWeight - 100 * sc.Xs) ≤
      100 * ((near.card : ℝ) * sc.Xs) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ a, (min (u a) S.maxWeight - min (u a) (S.maxWeight - 100 * sc.Xs))
        ≤ ∑ a, (if a ∈ near then 100 * sc.Xs else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with ha
          · have h1 := (hmemN a).1 ha
            rw [min_eq_right h1.le]
            linarith [min_le_right (u a) S.maxWeight]
          · have h1 : u a ≤ S.maxWeight - 100 * sc.Xs := not_lt.1 fun h' => ha ((hmemN a).2 h')
            rw [min_eq_left h1, min_eq_left (h1.trans ht1R)]
            linarith
      _ = ∑ a ∈ near, 100 * sc.Xs := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = 100 * ((near.card : ℝ) * sc.Xs) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hD : ∑ a, min (u a) (S.maxWeight - 100 * sc.Xs) =
      ∑ a ∈ nearᶜ, u a + (near.card : ℝ) * S.maxWeight - 100 * ((near.card : ℝ) * sc.Xs) := by
    rw [← Finset.sum_add_sum_compl near]
    have e1 : ∑ a ∈ near, min (u a) (S.maxWeight - 100 * sc.Xs) =
        (near.card : ℝ) * (S.maxWeight - 100 * sc.Xs) := by
      rw [Finset.sum_congr rfl fun a ha => min_eq_right ((hmemN a).1 ha).le, Finset.sum_const,
        nsmul_eq_mul]
    have e2 : ∑ a ∈ nearᶜ, min (u a) (S.maxWeight - 100 * sc.Xs) = ∑ a ∈ nearᶜ, u a :=
      Finset.sum_congr rfl fun a ha => min_eq_left
        (not_lt.1 fun h' => (Finset.mem_compl.1 ha) ((hmemN a).2 h'))
    rw [e1, e2]
    ring
  have hE : (D.W.natDegree : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) * (1 + 4 / 10000) := by
    have := D.natDegree_le
    rw [hdel] at this
    rw [hjr]
    linarith
  have hF : (near.card : ℝ) ≤ D.W.natDegree := by
    have := Finset.card_le_univ near
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hc3 : 98 / 100 * ((D.N * D.j0 : ℕ) : ℝ) ≤ near.card := by
    by_contra hc
    replace hc := not_le.1 hc
    have : (near.card : ℝ) * sc.Xs < 98 / 100 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs :=
      mul_lt_mul_of_pos_right hc n5
    linarith
  have hrX : (D.W.natDegree : ℝ) * sc.Xs ≤ ((D.N * D.j0 : ℕ) : ℝ) * (1 + 4 / 10000) * sc.Xs :=
    mul_le_mul_of_nonneg_right hE n5.le
  have hjpX : (near.card : ℝ) * sc.Xs ≤ (D.W.natDegree : ℝ) * sc.Xs :=
    mul_le_mul_of_nonneg_right hF n5.le
  have hjpX' : 98 / 100 * ((D.N * D.j0 : ℕ) : ℝ) * sc.Xs ≤ (near.card : ℝ) * sc.Xs :=
    mul_le_mul_of_nonneg_right hc3 n5.le
  refine ⟨hc1, hc2, hc3, by linarith, ?_, ?_, ?_⟩
  · rw [hprof _ ht1R, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  · rw [hL, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  · rw [hL, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith

structure RootCluster (D : WeierstrassData P sc pr ep0) where

  nuHat : RealValuation (RootClosure (MvPowerSeries (Fin (n + 1)) S.k))
  nuHat_ext : (P.rootSetting (P.zPrime ep0) pr.c0).IsNuExtension nuHat

  th : Fin D.W.natDegree → RootClosure (MvPowerSeries (Fin (n + 1)) S.k)
  th_spec : D.W.map (algebraMap _ _) = ∏ a, (Polynomial.X - Polynomial.C (th a))

  Kl : Finset (Fin D.W.natDegree)
  Kl_sub : Kl ⊆ nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)
  Kl_card : 9 / 10 * ((nearRoots nuHat th (S.maxWeight - 100 * sc.Xs)).card : ℝ) < Kl.card
  Kl_close : ∀ a ∈ Kl, ∀ b ∈ Kl,
    ((S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b)

theorem WeierstrassData.exists_rootCluster (h : HypZ P sc pr ep0)
    (D : WeierstrassData P sc pr ep0) : Nonempty (RootCluster D) := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.numbers
  obtain ⟨-, -, s3, s4, -, -, -, -, -⟩ := P.rootSetting_spec (P.zPrime ep0) pr.c0
  obtain ⟨nuHat, hnu⟩ := rootGaussValue_exists_extension
    (P.rootSetting (P.zPrime ep0) pr.c0).nu (P.rootSetting (P.zPrime ep0) pr.c0).nu_ne_top
  have hext : (P.rootSetting (P.zPrime ep0) pr.c0).IsNuExtension nuHat := hnu
  obtain ⟨th, hth⟩ := goodWeierstrass_exists_roots
    (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) (RootClosure (MvPowerSeries (Fin (n + 1)) S.k)))
    D.W D.isWeierstrass.1
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := D.profile h nuHat hext th hth
  obtain ⟨Wt, hWm, hWdeg, hWred, hWnu⟩ := P.rootSetting_exists_lift (P.zPrime ep0) pr.c0
    pr.constantCoeff_c0 D.W D.isWeierstrass h.weights_pos
  have hR : 0 < S.maxWeight := by linarith
  have hdel : gaugeDelta = 1 / 10000 := rfl
  have hjr1 : (1 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := by
    have : 1 ≤ D.N * D.j0 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.1 D.N_pos) (Nat.one_le_iff_ne_zero.1 D.j0_pos))
    exact_mod_cast this
  have ha_pos : 0 < D.a := by
    have h1 := D.a_ge
    rw [hdel] at h1
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.N_pos
    have hj01 : (1 : ℝ) ≤ D.j0 := by exact_mod_cast D.j0_pos
    have h2 : 0 < D.a / S.maxWeight := by nlinarith
    exact (div_pos_iff_of_pos_right hR).1 h2
  obtain ⟨near, hnear_def⟩ : ∃ s, s = nearRoots nuHat th (S.maxWeight - 100 * sc.Xs) := ⟨_, rfl⟩
  rw [← hnear_def] at q3 q4 q6 q7
  have hfarv : ∀ a, a ∉ near →
      nuHat (th a) = (((nuHat (th a)).untopD 0 : ℝ) : WithTop ℝ) := by
    intro a ha
    rw [hnear_def] at ha
    simp only [nearRoots, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    generalize nuHat (th a) = v at ha ⊢
    induction v using WithTop.recTopCoe with
    | top => exact absurd ha (not_le.2 (WithTop.coe_lt_top _))
    | coe x => simp
  have hcard : (0 : ℝ) < near.card := by linarith
  have hcard1 : 1 ≤ near.card := by
    have : 0 < near.card := by exact_mod_cast hcard
    omega
  have hL : ∑ a ∈ nearᶜ, nuHat (th a) =
      ((∑ a ∈ nearᶜ, (nuHat (th a)).untopD 0 : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_sum]
    exact Finset.sum_congr rfl fun a ha => hfarv a (Finset.mem_compl.1 ha)
  have haW : ((D.a : ℝ) : WithTop ℝ) ≤ (P.rootSetting (P.zPrime ep0) pr.c0).nuKO Wt := by
    rw [hWnu]
    exact (goodWeierstrass_coe_le_toWithTop _).trans
      (centreValuation_toWithTop_monotone D.ubar_W)
  have hoW : ((D.a / S.maxWeight : ℝ) : WithTop ℝ) ≤
      (P.rootSetting (P.zPrime ep0) pr.c0).Ord ((P.rootSetting (P.zPrime ep0) pr.c0).redPoly Wt) := by
    rw [hWred]
    exact D.Ord_ge
  have haW' : (∑ a ∈ nearᶜ, (nuHat (th a)).untopD 0) +
      (near.card : ℝ) * (S.maxWeight - 3 * sc.Xs) ≤ D.a := by
    rw [hL, ← WithTop.coe_add, WithTop.coe_le_coe] at q7
    exact q7
  have hoW' : (D.W.natDegree : ℝ) - D.a / S.maxWeight ≤ 1 / 1000 * (near.card : ℝ) := by
    have h1 := D.natDegree_sub_le
    rw [hdel] at h1
    have h2 : ((D.N * D.j0 : ℕ) : ℝ) = (D.N : ℝ) * D.j0 := by push_cast; ring
    rw [h2] at q3
    linarith
  have hclu := (P.rootSetting (P.zPrime ep0) pr.c0).exists_cluster Wt hWm hWdeg th
    (by rw [hWred]; exact hth) nuHat hext sc.Xs n5 (by rw [s3]; exact n6) D.a (D.a / S.maxWeight)
    haW hoW (fun a => (nuHat (th a)).untopD 0)
    (fun a ha => le_of_eq (hfarv a (by rw [s3] at ha; rwa [hnear_def])))
    (by rw [s3, ← hnear_def]; exact hcard1) (by rw [s3, ← hnear_def]; exact q4)
    (by rw [s3, ← hnear_def]; exact haW') (by rw [s3, ← hnear_def]; exact hoW')
  rw [s3, s4] at hclu
  obtain ⟨Kl, hKsub, hKcard, hKclose⟩ := hclu
  exact ⟨⟨nuHat, hext, th, hth, Kl, hKsub, hKcard, hKclose⟩⟩

theorem RootCluster.card_bounds (h : HypZ P sc pr ep0) {D : WeierstrassData P sc pr ep0}
    (RC : RootCluster D) :
    87 / 100 * (D.W.natDegree : ℝ) < RC.Kl.card ∧ 88 / 100 * ((D.N * D.j0 : ℕ) : ℝ) < RC.Kl.card ∧
      S.maxWeight < S.maxWeight + (P.zPrime ep0 : ℝ) / 2 - 70 * sc.Xs := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.numbers
  obtain ⟨-, -, q3, q4, -, -, -⟩ := D.profile h RC.nuHat RC.nuHat_ext RC.th RC.th_spec
  have hK := RC.Kl_card
  have hjr0 : (0 : ℝ) ≤ ((D.N * D.j0 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hZp : ((P.zPrime ep0 : ℝ≥0) : ℝ) = (P.Z0 : ℝ) - ep0 := by
    simp only [zPrime]
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hZp]
  linarith

end ProjectedData

end LimitLemma

end LargeCharacteristic
