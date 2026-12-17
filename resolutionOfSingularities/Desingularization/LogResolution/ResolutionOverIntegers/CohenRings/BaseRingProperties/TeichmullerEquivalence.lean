import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartPointCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.UnitBall
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal IsLocalRing
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem reduction_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c : WittVector p O) = c := by simp

theorem untiltNorm_sub_teichmuller_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (x - WittVector.teichmuller p (WittVector.constantCoeff x)) ≤ V.v (WittVector.constantCoeff ξ) := by
  have key : ∀ x : WittVector p O, ∃ y,
      x - WittVector.teichmuller p (WittVector.constantCoeff x) = (p : WittVector p O) * y := fun x => by
    have : x - WittVector.teichmuller p (WittVector.constantCoeff x) ∈ Ideal.span {(p : WittVector p O)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply, map_sub, reduction_teichmuller, sub_self]
    exact Ideal.mem_span_singleton.1 this
  obtain ⟨hT, hmul, -, -, -, h1, hc, -, -, hu, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨y, hy⟩ := key x
  obtain ⟨a, u, -, hu', e⟩ := hξ
  have e1 : WittVector.constantCoeff ξ = a := by
    rw [e, map_add, map_mul, reduction_teichmuller, PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]
  have e2 : untiltNorm V ξ (p : WittVector p O) = V.v a := by
    rw [← hT, hc (WittVector.teichmuller p a) ((p : WittVector p O) * (-u))
        (by
          rw [show WittVector.teichmuller p a - (p : WittVector p O) * -u = ξ by rw [e]; ring]
          exact Ideal.mem_span_singleton_self _),
      hmul, hu _ hu'.neg, mul_one]
  rw [hy, hmul, e2, e1]
  exact mul_le_of_le_one_right' (h1 _)

theorem untiltNorm_le_iff_of_valuation_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {r : ℝ≥0} (hr : V.v (WittVector.constantCoeff ξ) ≤ r)
    (x : WittVector p O) : untiltNorm V ξ x ≤ r ↔ V.v (WittVector.constantCoeff x) ≤ r := by
  obtain ⟨hT, -, hadd, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h := (untiltNorm_sub_teichmuller_le hξ x).trans hr
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · have := untiltNorm_sub_le V hξ x (x - WittVector.teichmuller p (WittVector.constantCoeff x))
    rw [sub_sub_cancel, hT] at this
    exact this.trans (max_le h' h)
  · have := hadd (x - WittVector.teichmuller p (WittVector.constantCoeff x))
      (WittVector.teichmuller p (WittVector.constantCoeff x))
    rw [sub_add_cancel, hT] at this
    exact this.trans (max_le h h')

theorem untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x < 1 ↔ V.v (WittVector.constantCoeff x) < 1 :=
  ⟨v_constantCoeff_lt_one_of_untiltNorm_lt_one V hξ, fun h =>
    ((untiltNorm_le_iff_of_valuation_le hξ (le_max_left _ _) x).2 (le_max_right _ _)).trans_lt (max_lt (v_constantCoeff_lt_one_of_isDistinguished V hξ) h)⟩

def IsTeichmullerEquiv (V : PerfectCompleteValuation p O) (ξ₁ x₁ ξ₂ x₂ : WittVector p O) : Prop :=
  ∃ c : O, c ≠ 0 ∧ untiltNorm V ξ₁ (x₁ - WittVector.teichmuller p c) < V.v c ∧
    untiltNorm V ξ₂ (x₂ - WittVector.teichmuller p c) < V.v c

theorem IsTeichmullerEquiv.symm {ξ₁ x₁ ξ₂ x₂ : WittVector p O} (h : IsTeichmullerEquiv V ξ₁ x₁ ξ₂ x₂) : IsTeichmullerEquiv V ξ₂ x₂ ξ₁ x₁ :=
  let ⟨c, a, b, d⟩ := h; ⟨c, a, d, b⟩

theorem untiltNorm_eq_of_sub_teichmuller_lt {ξ x : WittVector p O} {c : O} (hξ : IsDistinguished V ξ)
    (h : untiltNorm V ξ (x - WittVector.teichmuller p c) < V.v c) : untiltNorm V ξ x = V.v c := by
  rw [← (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 c] at h ⊢; exact untiltNorm_eq_of_sub_lt hξ h

theorem IsTeichmullerEquiv.trans {ξ₁ x₁ ξ₂ x₂ ξ₃ x₃ : WittVector p O} (h₂ : IsDistinguished V ξ₂) (h₃ : IsDistinguished V ξ₃)
    (h : IsTeichmullerEquiv V ξ₁ x₁ ξ₂ x₂) (h' : IsTeichmullerEquiv V ξ₂ x₂ ξ₃ x₃) : IsTeichmullerEquiv V ξ₁ x₁ ξ₃ x₃ := by
  obtain ⟨c, c0, a1, a2⟩ := h
  obtain ⟨c', -, b1, b2⟩ := h'
  have e : V.v c' = V.v c := (untiltNorm_eq_of_sub_teichmuller_lt h₂ b1).symm.trans (untiltNorm_eq_of_sub_teichmuller_lt h₂ a2)
  obtain ⟨d, rfl⟩ := V.dvd_of_le _ _ e.le
  have hp : 0 < V.v c := pos_iff_ne_zero.2 fun h => c0 (V.eq_zero _ h)
  have key : ∀ {ξ : WittVector p O}, IsDistinguished V ξ →
      (untiltNorm V ξ (WittVector.teichmuller p (c * d) - WittVector.teichmuller p c) < V.v c ↔ V.v (d - 1) < 1) :=
    fun {ξ} hξ => by
      rw [map_mul, ← mul_sub_one, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1,
        mul_lt_iff_lt_one_right hp, untiltNorm_lt_one_iff hξ, map_sub, reduction_teichmuller, map_one]
  have k1 : untiltNorm V ξ₂ (WittVector.teichmuller p (c * d) - WittVector.teichmuller p c) < V.v c := by
    have := untiltNorm_sub_le V h₂ (x₂ - WittVector.teichmuller p c) (x₂ - WittVector.teichmuller p (c * d))
    rw [sub_sub_sub_cancel_left] at this
    exact this.trans_lt (max_lt a2 (e ▸ b1))
  refine ⟨c, c0, a1, ?_⟩
  have := (ChartDistanceProperties.untiltNormIsValuation V ξ₃ h₃).2.2.1 (x₃ - WittVector.teichmuller p (c * d))
    (WittVector.teichmuller p (c * d) - WittVector.teichmuller p c)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt (e ▸ b2) ((key h₃).2 ((key h₂).1 k1)))

theorem IsTeichmullerEquiv.mul {ξ₁ x₁ y₁ ξ₂ x₂ y₂ : WittVector p O} (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂)
    (h : IsTeichmullerEquiv V ξ₁ x₁ ξ₂ x₂) (h' : IsTeichmullerEquiv V ξ₁ y₁ ξ₂ y₂) : IsTeichmullerEquiv V ξ₁ (x₁ * y₁) ξ₂ (x₂ * y₂) := by
  obtain ⟨c, c0, a1, a2⟩ := h
  obtain ⟨d, d0, b1, b2⟩ := h'
  have hp : ∀ {c : O}, c ≠ 0 → 0 < V.v c := fun c0 => pos_iff_ne_zero.2 fun h => c0 (V.eq_zero _ h)
  have key : ∀ {ξ x y : WittVector p O}, IsDistinguished V ξ → untiltNorm V ξ (x - WittVector.teichmuller p c) < V.v c →
      untiltNorm V ξ (y - WittVector.teichmuller p d) < V.v d →
      untiltNorm V ξ (x * y - WittVector.teichmuller p (c * d)) < V.v (c * d) := fun {ξ x y} hξ a b => by
    obtain ⟨hT, hmul, hadd, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
    rw [map_mul, map_mul, show x * y - WittVector.teichmuller p c * WittVector.teichmuller p d =
      (x - WittVector.teichmuller p c) * y + WittVector.teichmuller p c * (y - WittVector.teichmuller p d) by ring]
    refine (hadd _ _).trans_lt (max_lt ?_ ?_)
    · rw [hmul, untiltNorm_eq_of_sub_teichmuller_lt hξ b]; exact mul_lt_mul_of_pos_right a (hp d0)
    · rw [hmul, hT]; exact mul_lt_mul_of_pos_left b (hp c0)
  exact ⟨c * d, fun h => by
    have := congrArg V.v h
    rw [map_mul, map_zero] at this
    exact (mul_pos (hp c0) (hp d0)).ne' this, key h₁ a1 b1, key h₂ a2 b2⟩

theorem IsTeichmullerEquiv.of_span_eq {ξ₁ x₁ ξ₂ x₂ ξ₁' ξ₂' : WittVector p O} (h : IsTeichmullerEquiv V ξ₁ x₁ ξ₂ x₂)
    (e₁ : Ideal.span {ξ₁'} = Ideal.span {ξ₁}) (e₂ : Ideal.span {ξ₂'} = Ideal.span {ξ₂}) : IsTeichmullerEquiv V ξ₁' x₁ ξ₂' x₂ :=
  let ⟨c, c0, a1, a2⟩ := h; ⟨c, c0, by rwa [untiltNorm_congr V e₁], by rwa [untiltNorm_congr V e₂]⟩

theorem isTeichmullerEquiv_of_not_lt_one {ξ₁ x₁ ξ₂ x₂ : WittVector p O} (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) (hx : ¬ untiltNorm V ξ₁ x₁ < 1)
    (h : V.v (WittVector.constantCoeff x₁ - WittVector.constantCoeff x₂) < 1) : IsTeichmullerEquiv V ξ₁ x₁ ξ₂ x₂ := by
  have e : V.v (WittVector.constantCoeff x₁) = 1 :=
    le_antisymm (V.le_one _) (not_lt.1 fun h => hx ((untiltNorm_lt_one_iff h₁ _).2 h))
  refine ⟨WittVector.constantCoeff x₁, fun h0 => by simp [h0] at e, ?_, ?_⟩ <;> rw [e]
  · exact (untiltNorm_sub_teichmuller_le h₁ _).trans_lt (v_constantCoeff_lt_one_of_isDistinguished V h₁)
  · rw [untiltNorm_lt_one_iff h₂, map_sub, reduction_teichmuller, Valuation.map_sub_swap]; exact h

def closedBallIdeal (V : PerfectCompleteValuation p O) (r : ℝ≥0) : Ideal O where
  carrier := {x | V.v x ≤ r}
  add_mem' ha hb := (V.v.map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) ≤ r
    rw [map_mul]; exact (mul_le_of_le_one_left' (V.le_one c)).trans hx

noncomputable def reduceModClosedBall (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (r : ℝ≥0) (h : V.v (WittVector.constantCoeff ξ) ≤ r) :
    UntiltRing V ξ →+* O ⧸ closedBallIdeal V r :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp WittVector.constantCoeff) fun a ha => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ h

def IsNear (V : PerfectCompleteValuation p O) {D : Type u} [CommRing D] {ξ₁ ξ₂ : WittVector p O} (η₁ : D →+* UntiltRing V ξ₁)
    (η₂ : D →+* UntiltRing V ξ₂) : Prop :=
  ∃ r < 1, ∀ a w₁ w₂, Ideal.Quotient.mk _ w₁ = η₁ a → Ideal.Quotient.mk _ w₂ = η₂ a →
    V.v (WittVector.constantCoeff w₁ - WittVector.constantCoeff w₂) ≤ r

section
variable {D : Type u} [CommRing D] {ξ₁ ξ₂ : WittVector p O} {η₁ : D →+* UntiltRing V ξ₁} {η₂ : D →+* UntiltRing V ξ₂}

theorem isNear_of_reduceModClosedBall_comp_eq {r : ℝ≥0} (hr : r < 1) {h₁ h₂} (e : (reduceModClosedBall V ξ₁ r h₁).comp η₁ = (reduceModClosedBall V ξ₂ r h₂).comp η₂) :
    IsNear V η₁ η₂ :=
  ⟨r, hr, fun a w₁ w₂ e₁ e₂ => by
    have := congrArg (fun f => f a) e
    simp only [RingHom.comp_apply, ← e₁, ← e₂] at this
    exact Ideal.Quotient.eq.1 this⟩

theorem exists_reduceModClosedBall_comp_eq_of_lifts_close (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) {r₁ : ℝ≥0} (hr₁ : r₁ < 1)
    (h : ∀ a, ∃ w₁ w₂, Ideal.Quotient.mk _ w₁ = η₁ a ∧ Ideal.Quotient.mk _ w₂ = η₂ a ∧
      V.v (WittVector.constantCoeff w₁ - WittVector.constantCoeff w₂) ≤ r₁)
    {r₀ : ℝ≥0} (h₀ : r₀ < 1) :
    ∃ r < 1, r₀ ≤ r ∧ ∃ a₁ a₂, (reduceModClosedBall V ξ₁ r a₁).comp η₁ = (reduceModClosedBall V ξ₂ r a₂).comp η₂ := by
  refine ⟨max (max r₀ r₁) (max (V.v (WittVector.constantCoeff ξ₁)) (V.v (WittVector.constantCoeff ξ₂))),
    max_lt (max_lt h₀ hr₁) (max_lt (v_constantCoeff_lt_one_of_isDistinguished V h₁) (v_constantCoeff_lt_one_of_isDistinguished V h₂)),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), RingHom.ext fun a => ?_⟩
  obtain ⟨w₁, w₂, e₁, e₂, h⟩ := h a
  simp only [RingHom.comp_apply, ← e₁, ← e₂]
  exact Ideal.Quotient.eq.2 (h.trans ((le_max_right _ _).trans (le_max_left _ _)))

theorem IsNear.exists_lt_one_lifts_dist_le (h : IsNear V η₁ η₂) : ∃ r < 1, ∀ a, ∃ w₁ w₂, Ideal.Quotient.mk _ w₁ = η₁ a ∧
    Ideal.Quotient.mk _ w₂ = η₂ a ∧ V.v (WittVector.constantCoeff w₁ - WittVector.constantCoeff w₂) ≤ r :=
  let ⟨r, hr, h⟩ := h
  ⟨r, hr, fun a =>
    let ⟨w₁, e₁⟩ := Ideal.Quotient.mk_surjective (η₁ a)
    let ⟨w₂, e₂⟩ := Ideal.Quotient.mk_surjective (η₂ a)
    ⟨w₁, w₂, e₁, e₂, h a w₁ w₂ e₁ e₂⟩⟩

theorem reduceModClosedBall_eq_zero_of_le (hξ : IsDistinguished V ξ₁) {r : ℝ≥0} (h) {x : UntiltRing V ξ₁} (hx : untiltRingNorm V ξ₁ x ≤ r) : reduceModClosedBall V ξ₁ r h x = 0 := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V hξ] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((untiltNorm_le_iff_of_valuation_le hξ h w).1 hx)

def IsTeichmullerEquivUntilt (V : PerfectCompleteValuation p O) {ξ₁ ξ₂ : WittVector p O} (x₁ : UntiltRing V ξ₁) (x₂ : UntiltRing V ξ₂) : Prop :=
  ∃ c : O, c ≠ 0 ∧ untiltRingNorm V _ (x₁ - Ideal.Quotient.mk _ (WittVector.teichmuller p c)) < V.v c ∧
    untiltRingNorm V _ (x₂ - Ideal.Quotient.mk _ (WittVector.teichmuller p c)) < V.v c

theorem isTeichmullerEquivUntilt_mk_iff (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) (w₁ w₂ : WittVector p O) :
    IsTeichmullerEquivUntilt V (Ideal.Quotient.mk (Ideal.span {ξ₁}) w₁ : UntiltRing V ξ₁) (Ideal.Quotient.mk (Ideal.span {ξ₂}) w₂ : UntiltRing V ξ₂) ↔
      IsTeichmullerEquiv V ξ₁ w₁ ξ₂ w₂ := by
  simp only [IsTeichmullerEquivUntilt, IsTeichmullerEquiv, ← map_sub, untiltRingNorm_mk V h₁, untiltRingNorm_mk V h₂]

theorem IsTeichmullerEquivUntilt.mul (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) {x₁ y₁ : UntiltRing V ξ₁} {x₂ y₂ : UntiltRing V ξ₂} (h : IsTeichmullerEquivUntilt V x₁ x₂)
    (h' : IsTeichmullerEquivUntilt V y₁ y₂) : IsTeichmullerEquivUntilt V (x₁ * y₁) (x₂ * y₂) := by
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  rw [← map_mul, ← map_mul]
  exact (isTeichmullerEquivUntilt_mk_iff h₁ h₂ _ _).2 (((isTeichmullerEquivUntilt_mk_iff h₁ h₂ _ _).1 h).mul h₁ h₂ ((isTeichmullerEquivUntilt_mk_iff h₁ h₂ _ _).1 h'))

theorem isTeichmullerEquivUntilt_of_isUnit (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) (h : IsNear V η₁ η₂) {u : D} (hu : IsUnit u) :
    IsTeichmullerEquivUntilt V (η₁ u) (η₂ u) := by
  obtain ⟨r, hr, h⟩ := h.exists_lt_one_lifts_dist_le
  obtain ⟨w₁, w₂, e₁, e₂, h⟩ := h u
  have := untiltRingNorm_eq_one_of_isUnit V h₁ (hu.map η₁)
  rw [← e₁, untiltRingNorm_mk V h₁] at this
  rw [← e₁, ← e₂]
  exact (isTeichmullerEquivUntilt_mk_iff h₁ h₂ _ _).2 (isTeichmullerEquiv_of_not_lt_one h₁ h₂ (this ▸ lt_irrefl _) (h.trans_lt hr))

theorem isTeichmullerEquivUntilt_prod_pow (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) (h : IsNear V η₁ η₂) {s : ℕ} {x : Fin s → D}
    (hx : ∀ i, IsTeichmullerEquivUntilt V (η₁ (x i)) (η₂ (x i))) (a : Fin s → ℕ) :
    IsTeichmullerEquivUntilt V (η₁ (∏ i, x i ^ a i)) (η₂ (∏ i, x i ^ a i)) := by
  refine Finset.prod_induction _ (fun y => IsTeichmullerEquivUntilt V (η₁ y) (η₂ y))
    (fun _ _ a b => by simpa only [map_mul] using a.mul h₁ h₂ b)
    (isTeichmullerEquivUntilt_of_isUnit h₁ h₂ h isUnit_one) fun i _ => ?_
  induction a i with
  | zero => exact pow_zero (x i) ▸ isTeichmullerEquivUntilt_of_isUnit h₁ h₂ h isUnit_one
  | succ m ih => simpa only [pow_succ, map_mul] using ih.mul h₁ h₂ (hx i)

end

def InUnitBall (V : PerfectCompleteValuation p O) {n : ℕ} {S' : Type u} [CommRing S'] (C : StrictLogChart p n S') (ξ₁ : WittVector p O)
    (j₁ : S' →+* WittVector p O) (ξ₂ : WittVector p O) (j₂ : S' →+* WittVector p O) : Prop :=
  (∃ r < 1, ∀ s, V.v (WittVector.constantCoeff (j₁ s) - WittVector.constantCoeff (j₂ s)) ≤ r) ∧
    ∀ l ∈ C.xs, IsTeichmullerEquiv V ξ₁ (j₁ (C.coord l)) ξ₂ (j₂ (C.coord l))

theorem isNear_comp_and_monomial_equiv_iff_inUnitBall {n : ℕ} {S' : Type u} [CommRing S'] (C : StrictLogChart p n S') (z : Ideal (ChartQuotient C)) [z.IsPrime] {D : Type u}
    [CommRing D] [IsLocalRing D] [IsNoetherianRing D] (ρz : D →+* Localization.AtPrime z)
    (hm : (maximalIdeal D).map ρz = maximalIdeal _) (hres : ∀ y, ∃ r, y - ρz r ∈ maximalIdeal _) {s : ℕ}
    (ι : Fin s → Fin n)
    (x0 : Fin s → D) (hι : ∀ l, l ∈ C.xs ↔ ∃ i, ι i = l)
    (hx : ∀ i, ∃ w, IsUnit w ∧ ρz (x0 i) = algebraMap (ChartQuotient C) _ (Ideal.Quotient.mk _ (C.coord (ι i))) * w)
    (M : D → Prop)
    (hM : ∀ m, M m → ∃ (a : Fin s → ℕ) (u : D), IsUnit u ∧ m = (∏ i, x0 i ^ a i) * u) (hM' : ∀ i, M (x0 i))
    {ξ₁ ξ₂ : WittVector p O}
    (h₁ : IsDistinguished V ξ₁) (h₂ : IsDistinguished V ξ₂) {j₁ j₂ : S' →+* WittVector p O}
    (η₁ : Localization.AtPrime z →+* UntiltRing V ξ₁)
    (η₂ : Localization.AtPrime z →+* UntiltRing V ξ₂)
    (e₁ : ∀ s, η₁ (algebraMap (ChartQuotient C) _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (j₁ s))
    (e₂ : ∀ s, η₂ (algebraMap (ChartQuotient C) _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (j₂ s))
    (c₁ : ∀ y ∈ maximalIdeal D, untiltRingNorm V _ (η₁ (ρz y)) < 1)
    (c₂ : ∀ y ∈ maximalIdeal D, untiltRingNorm V _ (η₂ (ρz y)) < 1) :
    (IsNear V (η₁.comp ρz) (η₂.comp ρz) ∧ ∀ m, M m → IsTeichmullerEquivUntilt V (η₁ (ρz m)) (η₂ (ρz m))) ↔ InUnitBall V C ξ₁ j₁ ξ₂ j₂ := by
  have ht : ∀ l, IsTeichmullerEquivUntilt V (η₁ (algebraMap (ChartQuotient C) _ (Ideal.Quotient.mk _ (C.coord l))))
      (η₂ (algebraMap (ChartQuotient C) _ (Ideal.Quotient.mk _ (C.coord l)))) ↔
      IsTeichmullerEquiv V ξ₁ (j₁ (C.coord l)) ξ₂ (j₂ (C.coord l)) := fun l => by rw [e₁, e₂, isTeichmullerEquivUntilt_mk_iff h₁ h₂]
  constructor
  · rintro ⟨hn, hs⟩
    obtain ⟨r₁, hr₁, hn⟩ := hn.exists_lt_one_lifts_dist_le
    obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (maximalIdeal D) : (maximalIdeal D).FG)
    have hGm : ∀ g ∈ G, g ∈ maximalIdeal D := fun g hg => hG ▸ Ideal.subset_span hg
    obtain ⟨r, hr, h0, a₁, a₂, e⟩ := exists_reduceModClosedBall_comp_eq_of_lifts_close h₁ h₂ hr₁ hn
      (r₀ := G.sup fun g => max (untiltRingNorm V _ (η₁ (ρz g))) (untiltRingNorm V _ (η₂ (ρz g))))
      ((Finset.sup_lt_iff zero_lt_one).2 fun g hg => max_lt (c₁ g (hGm g hg)) (c₂ g (hGm g hg)))
    have k₁ : maximalIdeal _ ≤ RingHom.ker ((reduceModClosedBall V ξ₁ r a₁).comp η₁) := by
      rw [← hm, ← hG, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact reduceModClosedBall_eq_zero_of_le h₁ a₁ (((le_max_left _ _).trans (Finset.le_sup
        (f := fun g => max (untiltRingNorm V _ (η₁ (ρz g))) (untiltRingNorm V _ (η₂ (ρz g)))) hg)).trans h0)
    have k₂ : maximalIdeal _ ≤ RingHom.ker ((reduceModClosedBall V ξ₂ r a₂).comp η₂) := by
      rw [← hm, ← hG, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact reduceModClosedBall_eq_zero_of_le h₂ a₂ (((le_max_right _ _).trans (Finset.le_sup
        (f := fun g => max (untiltRingNorm V _ (η₁ (ρz g))) (untiltRingNorm V _ (η₂ (ρz g)))) hg)).trans h0)
    have hN : IsNear V η₁ η₂ := isNear_of_reduceModClosedBall_comp_eq hr (RingHom.ext fun y => by
      obtain ⟨x, hy⟩ := hres y
      have b₁ := k₁ hy
      have b₂ := k₂ hy
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at b₁ b₂
      exact b₁.trans ((congrArg (fun f => f x) e).trans b₂.symm))
    refine ⟨let ⟨r', hr', h⟩ := hN; ⟨r', hr', fun s => h _ _ _ (e₁ s).symm (e₂ s).symm⟩, fun l hl => ?_⟩
    obtain ⟨i, rfl⟩ := (hι l).1 hl
    obtain ⟨w, hw, e'⟩ := hx i
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    have := (hs _ (hM' i)).mul h₁ h₂ (isTeichmullerEquivUntilt_of_isUnit h₁ h₂ hN (IsUnit.of_mul_eq_one_right _ hw'))
    rwa [← map_mul, ← map_mul, e', mul_assoc, hw', mul_one, ht] at this
  · rintro ⟨⟨r₁, hr₁, hn⟩, hs⟩
    obtain ⟨r, hr, -, a₁, a₂, e⟩ := exists_reduceModClosedBall_comp_eq_of_lifts_close (η₁ := η₁.comp (algebraMap (ChartQuotient C) _))
      (η₂ := η₂.comp (algebraMap (ChartQuotient C) _)) h₁ h₂ hr₁
      (fun a => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact ⟨_, _, (e₁ s).symm, (e₂ s).symm, hn s⟩) zero_lt_one
    have e' : (reduceModClosedBall V ξ₁ r a₁).comp η₁ = (reduceModClosedBall V ξ₂ r a₂).comp η₂ := IsLocalization.ringHom_ext z.primeCompl e
    have hN : IsNear V η₁ η₂ := isNear_of_reduceModClosedBall_comp_eq hr e'
    have hN' : IsNear V (η₁.comp ρz) (η₂.comp ρz) := let ⟨r', hr', h⟩ := hN; ⟨r', hr', fun a => h (ρz a)⟩
    refine ⟨hN', fun m hm' => ?_⟩
    obtain ⟨a, u, hu, rfl⟩ := hM m hm'
    have := (isTeichmullerEquivUntilt_prod_pow h₁ h₂ hN' (x := x0) (fun i => by
      obtain ⟨w, hw, e'⟩ := hx i
      simpa only [RingHom.comp_apply, e', map_mul] using
        ((ht _).2 (hs _ ((hι _).2 ⟨i, rfl⟩))).mul h₁ h₂ (isTeichmullerEquivUntilt_of_isUnit h₁ h₂ hN hw)) a).mul h₁ h₂
        (isTeichmullerEquivUntilt_of_isUnit h₁ h₂ hN' hu)
    simpa only [RingHom.comp_apply, map_mul] using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.UnitBall
