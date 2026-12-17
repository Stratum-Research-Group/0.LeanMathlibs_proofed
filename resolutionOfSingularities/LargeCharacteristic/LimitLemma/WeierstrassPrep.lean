import LargeCharacteristic.LimitLemma.RootData
import LargeCharacteristic.LimitLemma.TailSetting
import LargeCharacteristic.LimitLemma.FirstVariableSplit
import LargeCharacteristic.LimitLemma.ExpansionContinuity

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u
private theorem weierstrassPrep_coe_le_toWithTop (x : ℝ) :
    (x : WithTop ℝ) ≤ centreValuation_toWithTop (ENNReal.ofReal x) := by
  show (x : WithTop ℝ) ≤ centreValuation_toWithTop ((x.toNNReal : ℝ≥0) : ℝ≥0∞)
  rw [centreValuation_toWithTop_coe, WithTop.coe_le_coe]
  exact Real.le_coe_toNNReal x

theorem weierstrassPrep_mem_of_Y_mul {σ k : Type*} [Fintype σ] [Field k] [DecidableEq σ]
    (C : Centre σ k) (s : σ) {a : ℝ} {g : MvPowerSeries σ k} (hg : C.Y s * g ∈ C.ideal a) :
    g ∈ C.ideal (a - C.w s) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.mem_ideal_iff hφ] at hg ⊢
  intro b hb
  have h1 : coeff (b + Finsupp.single s 1) (φ (C.Y s * g)) ≠ 0 := by
    rw [map_mul, hφ, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_add_self,
      add_tsub_cancel_right, one_mul]
    exact hb
  have h2 := hg _ h1
  rw [exponentWeight_add, exponentWeight_single] at h2
  linarith

private theorem weierstrassPrep_hasSubst {k : Type*} [Field k] {m : ℕ}
    {c : MvPowerSeries (Fin m) k} (hc : constantCoeff c = 0) :
    MvPowerSeries.HasSubst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s => by
    refine Fin.cases ?_ (fun i => ?_) s
    · simpa using hc
    · simp

private def weierstrassPrep_retract {k : Type*} [Field k] {m : ℕ}
    (c : MvPowerSeries (Fin m) k) (hc : constantCoeff c = 0) :
    MvPowerSeries (Fin (m + 1)) k →ₐ[k] MvPowerSeries (Fin m) k :=
  MvPowerSeries.substAlgHom (weierstrassPrep_hasSubst hc)

private theorem weierstrassPrep_retract_X_zero {k : Type*} [Field k] {m : ℕ}
    {c : MvPowerSeries (Fin m) k} (hc : constantCoeff c = 0) :
    weierstrassPrep_retract c hc (X 0) = c := by
  simp [weierstrassPrep_retract, MvPowerSeries.subst_X (weierstrassPrep_hasSubst hc)]

private theorem weierstrassPrep_retract_tailEmb {k : Type*} [Field k] {m : ℕ}
    {c : MvPowerSeries (Fin m) k} (hc : constantCoeff c = 0) (h : MvPowerSeries (Fin m) k) :
    weierstrassPrep_retract c hc (tailEmb k m h) = h := by
  simp only [weierstrassPrep_retract, MvPowerSeries.substAlgHom_apply, tailEmb,
    MvPowerSeries.rename_eq_subst]
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
    (weierstrassPrep_hasSubst hc)]
  have e : (fun s => MvPowerSeries.subst (Fin.cons c X : Fin (m + 1) → MvPowerSeries (Fin m) k)
      ((X ∘ Fin.succ : Fin m → MvPowerSeries (Fin (m + 1)) k) s)) =
      (X : Fin m → MvPowerSeries (Fin m) k) := by
    funext s
    simp [MvPowerSeries.subst_X (weierstrassPrep_hasSubst hc)]
  rw [e, MvPowerSeries.subst_self]
  rfl

private theorem weierstrassPrep_retract_mem {k : Type*} [Field k] {m : ℕ}
    (C : Centre (Fin (m + 1)) k) (Ct : Centre (Fin m) k) {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0)
    (hY : C.Y = Fin.cons (X 0 - tailEmb k m c) (fun i => tailEmb k m (Ct.Y i)))
    (hw : ∀ i, C.w i.succ = Ct.w i) {a : ℝ} {g : MvPowerSeries (Fin (m + 1)) k}
    (hg : g ∈ C.ideal a) : weierstrassPrep_retract c hc g ∈ Ct.ideal a := by
  have hle : Ideal.map (weierstrassPrep_retract c hc) (C.ideal a) ≤ Ct.ideal a := by
    rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hY0 : weierstrassPrep_retract c hc (C.Y 0) = 0 := by
      rw [hY, Fin.cons_zero, map_sub, weierstrassPrep_retract_X_zero,
        weierstrassPrep_retract_tailEmb, sub_self]
    have hYs : ∀ i, weierstrassPrep_retract c hc (C.Y i.succ) = Ct.Y i := by
      intro i
      rw [hY, Fin.cons_succ, weierstrassPrep_retract_tailEmb]
    rw [familyMonomial, map_prod, Fin.prod_univ_succ, map_pow, hY0]
    simp only [map_pow, hYs]
    rcases Nat.eq_zero_or_pos (b 0) with h0 | h0
    · rw [h0, pow_zero, one_mul]
      have hwt : a ≤ exponentWeight Ct.w (Finsupp.tail b) := by
        rw [exponentWeight, Fin.sum_univ_succ, h0] at hb
        simpa [exponentWeight, Finsupp.tail_apply, hw] using hb
      have := Ct.familyMonomial_mem_ideal hwt
      simpa [familyMonomial, Finsupp.tail_apply] using this
    · rw [zero_pow h0.ne', zero_mul]
      exact Ideal.zero_mem _
  exact hle (Ideal.mem_map_of_mem _ hg)

theorem weierstrassPrep_coeff_mem {k : Type*} [Field k] {m : ℕ}
    (C : Centre (Fin (m + 1)) k) (Ct : Centre (Fin m) k) {c : MvPowerSeries (Fin m) k}
    (hc : constantCoeff c = 0)
    (hY : C.Y = Fin.cons (X 0 - tailEmb k m c) (fun i => tailEmb k m (Ct.Y i)))
    (hw : ∀ i, C.w i.succ = Ct.w i) (i : ℕ) :
    ∀ (W : Polynomial (MvPowerSeries (Fin m) k)) (a : ℝ),
      W.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c) ∈ C.ideal a →
      W.coeff i ∈ Ct.ideal (a - i * C.w 0) := by
  have h0 : ∀ (W : Polynomial (MvPowerSeries (Fin m) k)) (a : ℝ),
      W.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c) ∈ C.ideal a →
      W.coeff 0 ∈ Ct.ideal a := by
    intro W a hW
    have hmem := weierstrassPrep_retract_mem C Ct hc hY hw hW
    have hev := Polynomial.hom_eval₂ W (tailEmb k m).toRingHom
      (weierstrassPrep_retract c hc).toRingHom (X 0 - tailEmb k m c)
    have h1 : (weierstrassPrep_retract c hc).toRingHom (X 0 - tailEmb k m c) = 0 := by
      show weierstrassPrep_retract c hc (X 0 - tailEmb k m c) = 0
      rw [map_sub, weierstrassPrep_retract_X_zero, weierstrassPrep_retract_tailEmb, sub_self]
    rw [h1, Polynomial.eval₂_at_zero] at hev
    have h2 : ((weierstrassPrep_retract c hc).toRingHom.comp (tailEmb k m).toRingHom) (W.coeff 0) =
        W.coeff 0 := weierstrassPrep_retract_tailEmb hc _
    rw [h2] at hev
    have h3 : weierstrassPrep_retract c hc
        (W.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c)) = W.coeff 0 := hev
    rw [h3] at hmem
    exact hmem
  induction i with
  | zero => intro W a hW; simpa using h0 W a hW
  | succ i ih =>
    intro W a hW
    have hsplit : W.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c) =
        tailEmb k m (W.coeff 0) + (X 0 - tailEmb k m c) *
          W.divX.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add W]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
      show _ = (tailEmb k m).toRingHom (W.coeff 0) + _
      ring
    have hc0 : tailEmb k m (W.coeff 0) ∈ C.ideal a :=
      tailEmb_map_ideal_le Ct C (fun i => by rw [hY, Fin.cons_succ]) hw a
        (Ideal.mem_map_of_mem _ (h0 W a hW))
    have hrest : C.Y 0 * W.divX.eval₂ (tailEmb k m).toRingHom (X 0 - tailEmb k m c) ∈
        C.ideal a := by
      have := Ideal.sub_mem _ hW hc0
      rw [hsplit, add_sub_cancel_left] at this
      rwa [hY, Fin.cons_zero]
    have := ih W.divX (a - C.w 0) (weierstrassPrep_mem_of_Y_mul C 0 hrest)
    rw [Polynomial.coeff_divX] at this
    convert this using 2
    push_cast
    ring

theorem weierstrassPrep_value_ge_of_mem {σ k : Type*} [Fintype σ] [Field k]
    (C C' : Centre σ k) (hY : C.Y = C'.Y) {e : ℝ} (he : 0 ≤ e) (hw : ∀ s, e * C.w s ≤ C'.w s)
    {s : ℝ} {h : MvPowerSeries σ k} (hh : h ∈ C.ideal s) :
    ENNReal.ofReal (e * s) ≤ C'.value h := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  have hφ' : ∀ i, φ (C'.Y i) = X i := fun i => by rw [← hY]; exact hφ i
  rw [C'.value_eq_iInf hφ']
  refine le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_
  have h1 := (C.mem_ideal_iff hφ s h).1 hh b hb
  calc e * s ≤ e * exponentWeight C.w b := mul_le_mul_of_nonneg_left h1 he
    _ = ∑ i, (b i : ℝ) * (e * C.w i) := by
        rw [exponentWeight, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ exponentWeight C'.w b :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (Nat.cast_nonneg _)
theorem weierstrassPrep_maximalIdeal_eq_span {k : Type*} [Field k] {m : ℕ} :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) k) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro f hf
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal] at hf
    rw [ExpansionContinuity.eq_sum_X_mul_part hf]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← seriesMaximalIdeal_eq]
    exact X_mem_seriesMaximalIdeal i

private instance weierstrassPrep_isAdicComplete {k : Type*} [Field k] {m : ℕ} :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) k))
      (MvPowerSeries (Fin m) k) := by
  rw [weierstrassPrep_maximalIdeal_eq_span]
  infer_instance

theorem weierstrassPrep_finSuccEquiv_tailEmb {k : Type*} [Field k] {m : ℕ}
    (h : MvPowerSeries (Fin m) k) :
    MvPowerSeries.finSuccEquiv k m (tailEmb k m h) = PowerSeries.C h := by
  ext j x
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_pos rfl]
    have e : Finsupp.cons 0 x = Finsupp.embDomain (Fin.succEmb m) x := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Finsupp.cons_zero, Finsupp.embDomain_notin_range]
        rintro ⟨y, hy⟩
        exact Fin.succ_ne_zero y hy
      · rw [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (Fin.succEmb m) x i).symm
    rw [e]
    exact MvPowerSeries.coeff_embDomain_rename _ h x
  · rw [if_neg hj.ne', coeff_zero]
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have := congrArg (fun z : Fin (m + 1) →₀ ℕ => z 0) hy
    simp only [Finsupp.cons_zero] at this
    rw [Finsupp.mapDomain_notin_range] at this
    · omega
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi

theorem weierstrassPrep_constantCoeff_finSuccEquiv {k : Type*} [Field k] {m : ℕ}
    (G : MvPowerSeries (Fin (m + 1)) k) (j : ℕ) :
    constantCoeff (PowerSeries.coeff j (MvPowerSeries.finSuccEquiv k m G)) =
      coeff (Finsupp.single 0 j) G := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_coeff_finSuccEquiv]
  have e : (Finsupp.cons j 0 : Fin (m + 1) →₀ ℕ) = Finsupp.single 0 j := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Finsupp.single_apply, (Fin.succ_ne_zero i).symm]
  rw [e]

def weierstrassPrep_line {k : Type*} [Field k] {m : ℕ} :
    MvPowerSeries (Fin (m + 1)) k →+* PowerSeries k :=
  (PowerSeries.map (constantCoeff (σ := Fin m) (R := k))).comp
    (MvPowerSeries.finSuccEquiv k m).toRingHom

theorem weierstrassPrep_coeff_line {k : Type*} [Field k] {m : ℕ}
    (G : MvPowerSeries (Fin (m + 1)) k) (j : ℕ) :
    PowerSeries.coeff j (weierstrassPrep_line G) = coeff (Finsupp.single 0 j) G := by
  show PowerSeries.coeff j (PowerSeries.map constantCoeff (MvPowerSeries.finSuccEquiv k m G)) = _
  rw [PowerSeries.coeff_map]
  exact weierstrassPrep_constantCoeff_finSuccEquiv G j

theorem weierstrassPrep_line_X_zero {k : Type*} [Field k] {m : ℕ} :
    weierstrassPrep_line (X 0 : MvPowerSeries (Fin (m + 1)) k) = PowerSeries.X := by
  show PowerSeries.map constantCoeff (MvPowerSeries.finSuccEquiv k m (X 0)) = _
  rw [MvPowerSeries.finSuccEquiv_X_zero, PowerSeries.map_X]

theorem weierstrassPrep_line_tailEmb {k : Type*} [Field k] {m : ℕ}
    (h : MvPowerSeries (Fin m) k) :
    weierstrassPrep_line (tailEmb k m h) = PowerSeries.C (constantCoeff h) := by
  show PowerSeries.map constantCoeff (MvPowerSeries.finSuccEquiv k m (tailEmb k m h)) = _
  rw [weierstrassPrep_finSuccEquiv_tailEmb, PowerSeries.map_C]

theorem weierstrassPrep_line_algEquiv {k : Type*} [Field k] {m : ℕ}
    (θ : MvPowerSeries (Fin (m + 1)) k ≃ₐ[k] MvPowerSeries (Fin (m + 1)) k)
    (hθ : ∀ i, weierstrassPrep_line (θ (X i)) = weierstrassPrep_line (X i : MvPowerSeries (Fin (m + 1)) k))
    (G : MvPowerSeries (Fin (m + 1)) k) :
    weierstrassPrep_line (θ G) = weierstrassPrep_line G := by
  classical
  have hpoly : ∀ P : MvPolynomial (Fin (m + 1)) k,
      weierstrassPrep_line (θ (P : MvPowerSeries (Fin (m + 1)) k)) =
        weierstrassPrep_line (P : MvPowerSeries (Fin (m + 1)) k) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h := θ.commutes c
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
      rw [MvPolynomial.coe_C, h]
    | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
    | mul_X p i hp => simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, hθ]
  have hord : ∀ (N : ℕ) (H : MvPowerSeries (Fin (m + 1)) k), H ∈ seriesMaximalIdeal _ k ^ N →
      (N : ℕ∞) ≤ (weierstrassPrep_line H).order := by
    intro N H hH
    refine PowerSeries.nat_le_order _ N fun j hj => ?_
    rw [weierstrassPrep_coeff_line]
    apply MvPowerSeries.coeff_of_lt_order
    have h1 := (le_seriesOrder_iff_mem_pow H N).2 hH
    refine lt_of_lt_of_le ?_ h1
    rw [Finsupp.degree_single]
    exact_mod_cast hj
  rw [← sub_eq_zero, ← PowerSeries.order_eq_top]
  by_contra hne
  obtain ⟨N0, hN0⟩ := ENat.ne_top_iff_exists.1 hne
  set N := N0 + 1 with hNdef
  suffices hsuff : (N : ℕ∞) ≤ (weierstrassPrep_line (θ G) - weierstrassPrep_line G).order by
    rw [← hN0] at hsuff
    exact absurd hsuff (by norm_cast; omega)
  have hr : G - (MvPowerSeries.truncTotal N G : MvPowerSeries (Fin (m + 1)) k) ∈
      seriesMaximalIdeal (Fin (m + 1)) k ^ N := by
    rw [← le_seriesOrder_iff_mem_pow]
    refine MvPowerSeries.nat_le_order fun x hx => ?_
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hx, sub_self]
  have he : weierstrassPrep_line (θ G) - weierstrassPrep_line G =
      weierstrassPrep_line (θ (G - (MvPowerSeries.truncTotal N G : MvPowerSeries (Fin (m + 1)) k))) -
        weierstrassPrep_line (G - (MvPowerSeries.truncTotal N G : MvPowerSeries (Fin (m + 1)) k)) := by
    simp only [map_sub]
    rw [hpoly]
    ring
  rw [he]
  rw [sub_eq_add_neg]
  refine le_trans ?_ (PowerSeries.min_order_le_order_add _ _)
  rw [PowerSeries.order_neg]
  exact le_min (hord N _ (FormalInverseFunction.algEquiv_mem_pow θ hr)) (hord N _ hr)

theorem weierstrassPrep_exists {k : Type*} [Field k] {m : ℕ} (c : MvPowerSeries (Fin (m + 1)) k)
    (hc : constantCoeff c = 0) (h : MvPowerSeries (Fin (m + 2)) k) (j : ℕ)
    (hj : coeff (Finsupp.single 0 j) h ≠ 0) :
    ∃ (U : MvPowerSeries (Fin (m + 2)) k) (W : Polynomial (MvPowerSeries (Fin (m + 1)) k)),
      IsUnit U ∧ IsWeierstrassPoly W ∧ W.natDegree ≤ j ∧
      h = U * W.eval₂ (tailEmb k (m + 1)).toRingHom (X 0 - tailEmb k (m + 1) c) := by
  classical
  obtain ⟨τ, hτ⟩ := (isParameters_iff_isStraightenable _).1
    (isParameters_cons_sub (isParameters_X (σ := Fin (m + 1)) (k := k)) hc)
  have hτ0 : τ (X 0 - tailEmb k (m + 1) c) = X 0 := by simpa using hτ 0
  have hτs : ∀ i : Fin (m + 1), τ (X i.succ) = X i.succ := by
    intro i
    have := hτ i.succ
    simpa [tailEmb, MvPowerSeries.rename_X] using this
  have hτA : ∀ a, τ (tailEmb k (m + 1) a) = tailEmb k (m + 1) a := fun a =>
    firstVariableSplit_algEquiv_rename τ hτs a
  have hτX : τ (X 0) = X 0 + tailEmb k (m + 1) c := by
    have := hτ0
    rw [map_sub, hτA] at this
    exact eq_add_of_sub_eq this
  have hτsX : τ.symm (X 0) = X 0 - tailEmb k (m + 1) c := by
    rw [AlgEquiv.symm_apply_eq]
    exact hτ0.symm
  have hτsA : ∀ a, τ.symm (tailEmb k (m + 1) a) = tailEmb k (m + 1) a := fun a => by
    rw [AlgEquiv.symm_apply_eq]
    exact (hτA a).symm
  have hline : weierstrassPrep_line (τ h) = weierstrassPrep_line h := by
    apply weierstrassPrep_line_algEquiv
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hτX, map_add, weierstrassPrep_line_tailEmb, hc, map_zero, add_zero]
    · rw [hτs]
  have hcoeffG : ∀ i, constantCoeff (PowerSeries.coeff i (MvPowerSeries.finSuccEquiv k (m + 1) (τ h))) =
      coeff (Finsupp.single 0 i) h := by
    intro i
    rw [weierstrassPrep_constantCoeff_finSuccEquiv, ← weierstrassPrep_coeff_line, hline,
      weierstrassPrep_coeff_line]
  have hne : PowerSeries.coeff j ((MvPowerSeries.finSuccEquiv k (m + 1) (τ h)).map
      (IsLocalRing.residue (MvPowerSeries (Fin (m + 1)) k))) ≠ 0 := by
    rw [PowerSeries.coeff_map, Ne, IsLocalRing.residue_eq_zero_iff, ← seriesMaximalIdeal_eq,
      mem_seriesMaximalIdeal, hcoeffG]
    exact hj
  have hg : (MvPowerSeries.finSuccEquiv k (m + 1) (τ h)).map
      (IsLocalRing.residue (MvPowerSeries (Fin (m + 1)) k)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hne
    exact hne rfl
  obtain ⟨W, hh, hfac⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  refine ⟨τ.symm ((MvPowerSeries.finSuccEquiv k (m + 1)).symm hh), W, ?_, ?_, ?_, ?_⟩
  · exact (hfac.isUnit.map _).map _
  · exact ⟨hfac.isDistinguishedAt.monic, fun i hi => hfac.isDistinguishedAt.mem hi⟩
  · rw [hfac.natDegree_eq_toNat_order_map]
    exact ENat.toNat_le_of_le_coe (PowerSeries.order_le j hne)
  · have hcomp : (MvPowerSeries.finSuccEquiv k (m + 1)).toRingHom.comp
        (tailEmb k (m + 1)).toRingHom = PowerSeries.C :=
      RingHom.ext fun a => weierstrassPrep_finSuccEquiv_tailEmb a
    have hW : (MvPowerSeries.finSuccEquiv k (m + 1))
        (W.eval₂ (tailEmb k (m + 1)).toRingHom (X 0)) = (W : PowerSeries _) := by
      have h1 := Polynomial.hom_eval₂ W (tailEmb k (m + 1)).toRingHom
        (MvPowerSeries.finSuccEquiv k (m + 1)).toRingHom (X 0)
      have h2 : (MvPowerSeries.finSuccEquiv k (m + 1)).toRingHom (X 0) = PowerSeries.X :=
        MvPowerSeries.finSuccEquiv_X_zero
      rw [hcomp, h2, Polynomial.eval₂_C_X_eq_coe] at h1
      exact h1
    have hcomp2 : τ.symm.toRingHom.comp (tailEmb k (m + 1)).toRingHom =
        (tailEmb k (m + 1)).toRingHom := RingHom.ext fun a => hτsA a
    have h4 : τ.symm (W.eval₂ (tailEmb k (m + 1)).toRingHom (X 0)) =
        W.eval₂ (tailEmb k (m + 1)).toRingHom (X 0 - tailEmb k (m + 1) c) := by
      have h1 := Polynomial.hom_eval₂ W (tailEmb k (m + 1)).toRingHom τ.symm.toRingHom (X 0)
      have h2 : τ.symm.toRingHom (X 0) = X 0 - tailEmb k (m + 1) c := hτsX
      rw [hcomp2, h2] at h1
      exact h1
    have h3 : (MvPowerSeries.finSuccEquiv k (m + 1)).symm (W : PowerSeries _) =
        W.eval₂ (tailEmb k (m + 1)).toRingHom (X 0) := by
      rw [AlgEquiv.symm_apply_eq]
      exact hW.symm
    have h5 : τ h = (MvPowerSeries.finSuccEquiv k (m + 1)).symm ((W : PowerSeries _) * hh) := by
      rw [← hfac.eq_mul, AlgEquiv.symm_apply_apply]
    calc h = τ.symm (τ h) := (AlgEquiv.symm_apply_apply τ h).symm
      _ = τ.symm ((MvPowerSeries.finSuccEquiv k (m + 1)).symm (W : PowerSeries _)) *
          τ.symm ((MvPowerSeries.finSuccEquiv k (m + 1)).symm hh) := by rw [h5, map_mul, map_mul]
      _ = _ := by rw [h3, h4, mul_comm]

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} (P : ProjectedData g S)

theorem weierstrassPrep_ord_ge (Z : ℝ≥0) (c0 : MvPowerSeries (Fin (n + 1)) S.k)
    (hc0 : constantCoeff c0 = 0) (W : Polynomial (MvPowerSeries (Fin (n + 1)) S.k)) (t : ℝ)
    (ht : ENNReal.ofReal t ≤ S.ubar (rootPolySeries S c0 W)) :
    ((t / S.maxWeight : ℝ) : WithTop ℝ) ≤ (P.rootSetting Z c0).Ord W := by
  classical
  obtain ⟨-, -, -, -, -, -, s7, -, -⟩ := P.rootSetting_spec Z c0
  rw [RootSetting.Ord, s7, le_rootGaussValue_iff]
  intro i
  have hcomp : W.comp (Polynomial.X + Polynomial.C 0) = W := by simp
  rw [hcomp]
  let C1 : Centre (Fin (n + 2)) S.k := ⟨Fin.cons (X 0 - S.embA c0) (fun i => S.embA (X i)),
    fun _ => 1, isParameters_cons_sub isParameters_X hc0, fun _ => zero_le_one⟩
  have hc0m : c0 ∈ (rootOrdCentre S.k (n + 1)).ideal 1 := by
    have h1 : c0 ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) S.k) := by
      rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
      exact hc0
    rw [weierstrassPrep_maximalIdeal_eq_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨j, rfl⟩
    exact Centre.standard_X_mem_ideal (fun _ => (1 : ℝ)) (fun _ => zero_le_one) j
  have hm1 : seriesMaximalIdeal (Fin (n + 2)) S.k ≤ C1.ideal 1 := by
    rw [seriesMaximalIdeal_eq, weierstrassPrep_maximalIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · have e : (X 0 : S.Ser) = C1.Y 0 + S.embA c0 := by simp [C1]
      rw [SetLike.mem_coe, e]
      refine Ideal.add_mem _ (C1.Y_mem_ideal 0) ?_
      exact tailEmb_map_ideal_le (rootOrdCentre S.k (n + 1)) C1 (fun i => rfl) (fun i => rfl) 1
        (Ideal.mem_map_of_mem _ hc0m)
    · have e : (X j.succ : S.Ser) = C1.Y j.succ := by
        simp [C1, tailEmb, MvPowerSeries.rename_X]
      rw [SetLike.mem_coe, e]
      exact C1.Y_mem_ideal j.succ
  have hpow : ∀ d : ℕ, seriesMaximalIdeal (Fin (n + 2)) S.k ^ d ≤ C1.ideal d := by
    intro d
    induction d with
    | zero =>
      rw [pow_zero, Nat.cast_zero, C1.ideal_of_nonpos le_rfl]
      exact le_top
    | succ d ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hm1).trans ((C1.ideal_mul_le _ _).trans (le_of_eq ?_))
      push_cast
      rfl
  have hmem : rootPolySeries S c0 W ∈ C1.ideal (t / S.maxWeight) := by
    rcases P.maxWeight_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, C1.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    by_cases hz : rootPolySeries S c0 W = 0
    · rw [hz]
      exact Ideal.zero_mem _
    have hub := S.ubar_le_maxWeight_mul_order hz
    have htd : t ≤ S.maxWeight * (seriesOrder (rootPolySeries S c0 W)).toNat :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (ht.trans hub)
    have htd' : t / S.maxWeight ≤ (seriesOrder (rootPolySeries S c0 W)).toNat := by
      rw [div_le_iff₀ hpos]
      linarith
    have hmp : rootPolySeries S c0 W ∈
        seriesMaximalIdeal (Fin (n + 2)) S.k ^ (seriesOrder (rootPolySeries S c0 W)).toNat :=
      (le_seriesOrder_iff_mem_pow _ _).1 (ENat.coe_toNat_le_self _)
    exact C1.ideal_antitone htd' (hpow _ hmp)
  have hci := weierstrassPrep_coeff_mem C1 (rootOrdCentre S.k (n + 1)) hc0 rfl (fun i => rfl) i W
    (t / S.maxWeight) hmem
  have hval := weierstrassPrep_value_ge_of_mem (rootOrdCentre S.k (n + 1))
    (rootOrdCentre S.k (n + 1)) rfl (e := 1) zero_le_one (fun s => by simp) hci
  rw [centreValuation_apply]
  refine le_trans ?_ ((weierstrassPrep_coe_le_toWithTop _).trans
    (centreValuation_toWithTop_monotone hval))
  simp [C1]

end ProjectedData

end LimitLemma

end LargeCharacteristic
