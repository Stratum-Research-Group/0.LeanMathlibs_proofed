import Foliation.AllRanks.Global.FieldCriterion.InvariantBlowupInvarianceHalf

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Classical

section GenJ4

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mem_adjoin_of_mapsTo {C : Subalgebra k E} (θ : Derivation k E E) (hθ : ∀ c ∈ C, θ c ∈ C) :
    ∀ x ∈ IntermediateField.adjoin k (C : Set E), θ x ∈ IntermediateField.adjoin k (C : Set E) := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin k _ (hθ x hx)
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hxm hym hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hxm hy) (mul_mem hym hx)

theorem derivation_mem_locE_of_mapsTo {B : Subalgebra k E} (P : Ideal B) (θ : Derivation k E E) (hθ : ∀ b ∈ B, θ b ∈ B) :
    ∀ x ∈ Stages.locE B P, θ x ∈ Stages.locE B P := by
  intro x hx
  unfold Stages.locE localizationAt at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_union_left _ (hθ x hx))
    · rw [Derivation.leibniz_inv, smul_eq_mul]
      have h1 : ((b : E))⁻¹ ∈ Algebra.adjoin k ((B : Set E) ∪ {x | ∃ b : B, b ∉ P ∧ x = (b : E)⁻¹}) :=
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩)
      have h2 : θ (b : E) ∈ Algebra.adjoin k ((B : Set E) ∪ {x | ∃ b : B, b ∉ P ∧ x = (b : E)⁻¹}) :=
        Algebra.subset_adjoin (Set.mem_union_left _ (hθ _ b.2))
      exact mul_mem (neg_mem (pow_mem h1 2)) h2
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hxm hym hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hxm hy) (mul_mem hym hx)

theorem exists_derivation_maximalIdeal_dvr [CharZero k] {O : Subalgebra k E} [IsDiscreteValuationRing O] (θ : Derivation k E E)
    (hθ : ∀ x ∈ O, θ x ∈ O) (J : Ideal O) (hJ0 : J ≠ ⊥) (hJ1 : J ≠ ⊤)
    (hθJ : ∀ x ∈ J, ∃ y ∈ J, θ (x : E) = (y : E)) :
    ∀ x ∈ IsLocalRing.maximalIdeal O, ∃ y ∈ IsLocalRing.maximalIdeal O, θ (x : E) = (y : E) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ0 hϖ
  have hn1 : n ≠ 0 := by
    rintro rfl; apply hJ1; rw [hn, pow_zero, Ideal.span_singleton_one]
  let t : O → O := fun x => ⟨θ x, hθ x x.2⟩
  have tmul : ∀ x y : O, t (x * y) = x * t y + y * t x := by
    intro x y
    apply Subtype.ext
    show θ ((x * y : O) : E) = ((x : E) * θ (y : E) + (y : E) * θ (x : E))
    rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have tpow : ∀ (x : O) (m : ℕ), t (x ^ (m + 1)) = ((m + 1 : ℕ) : O) * x ^ m * t x := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, tmul, ih]; push_cast; ring
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hϖJ : ϖ ^ n ∈ J := by rw [hn]; exact Ideal.subset_span rfl
  obtain ⟨y, hyJ, hy⟩ := hθJ _ hϖJ
  have hy' : t (ϖ ^ n) = y := Subtype.ext hy
  rw [hn, Ideal.mem_span_singleton'] at hyJ
  obtain ⟨z, rfl⟩ := hyJ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn1
  rw [tpow] at hy'
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have h2 : ((m + 1 : ℕ) : O) * t ϖ = ϖ * z := by
    have h3 : ϖ ^ m * (((m + 1 : ℕ) : O) * t ϖ) = ϖ ^ m * (ϖ * z) := by
      rw [pow_succ] at hy'; linear_combination hy'
    exact mul_left_cancel₀ (pow_ne_zero _ hϖ0) h3
  have hunit : IsUnit ((m + 1 : ℕ) : O) := by
    have hk : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have e : ((m + 1 : ℕ) : O) = algebraMap k O ((m + 1 : ℕ) : k) := by simp
    rw [e]; exact (IsUnit.mk0 _ hk).map (algebraMap k O)
  obtain ⟨u, hu⟩ := hunit
  have htϖ : t ϖ ∈ IsLocalRing.maximalIdeal O := by
    have e1 : t ϖ = ↑u⁻¹ * (ϖ * z) := by rw [← h2, ← hu, Units.inv_mul_cancel_left]
    rw [e1, mul_comm, mul_assoc]
    exact Ideal.mul_mem_right _ _ hϖm
  intro x hx
  refine ⟨t x, ?_, rfl⟩
  by_cases hx0 : x = 0
  · have e0 : t x = 0 := Subtype.ext (by simp [t, hx0])
    rw [e0]; exact zero_mem _
  obtain ⟨r, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  have hr : r ≠ 0 := by
    rintro rfl; apply (IsLocalRing.mem_maximalIdeal _).1 hx; simp
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [tmul, tpow]
  apply Ideal.add_mem
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htϖ)
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖm _ (Nat.succ_pos s))

theorem mem_valuationLogDerivations_of_isLocalRing (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {O : Subalgebra k E}
    [IsLocalRing O]
    (hOμ : ∀ x (hx : x ∈ K'), (0 ≤ μ ⟨x, hx⟩ ↔ x ∈ O)) (θ : Derivation k E E) (hK' : ∀ x ∈ K', θ x ∈ K')
    (hθ : ∀ x ∈ O, θ x ∈ O)
    (hθm : ∀ x (hxO : x ∈ O), (⟨x, hxO⟩ : O) ∈ IsLocalRing.maximalIdeal O →
      ∃ hy : θ x ∈ O, (⟨θ x, hy⟩ : O) ∈ IsLocalRing.maximalIdeal O) :
    θ ∈ InvariantIdeals.valuationLogDerivations K' μ := by

  have key : ∀ x (hx : x ∈ K'), x ≠ 0 → μ ⟨x, hx⟩ + μ ⟨x⁻¹, inv_mem hx⟩ = 0 := by
    intro x hx hx0
    rw [← AddValuation.map_mul]
    have : (⟨x, hx⟩ : K') * ⟨x⁻¹, inv_mem hx⟩ = 1 := Subtype.ext (by simp [hx0])
    rw [this, AddValuation.map_one]

  have pos_of : ∀ x (hx : x ∈ K') (hxO : x ∈ O), (⟨x, hxO⟩ : O) ∈ IsLocalRing.maximalIdeal O →
      0 < μ ⟨x, hx⟩ := by
    intro x hx hxO hm
    have h0 : 0 ≤ μ ⟨x, hx⟩ := (hOμ x hx).2 hxO
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : μ ⟨0, hx⟩ = ⊤ := by
          have : (⟨0, hx⟩ : K') = 0 := rfl
          rw [this, AddValuation.map_zero]
        rw [this] at h; exact WithTop.top_ne_coe h.symm
      have hk := key x hx hx0
      rw [← h, zero_add] at hk
      have hinvO : x⁻¹ ∈ O := (hOμ _ (inv_mem hx)).1 (le_of_eq hk.symm)
      apply (IsLocalRing.mem_maximalIdeal _).1 hm
      exact ⟨⟨⟨x, hxO⟩, ⟨x⁻¹, hinvO⟩, Subtype.ext (by simp [hx0]), Subtype.ext (by simp [hx0])⟩, rfl⟩
  refine ⟨hK', ?_, ?_⟩
  · rintro x ⟨hx, h0⟩
    have hxO : x ∈ O := (hOμ x hx).1 h0
    exact ⟨hK' x hx, (hOμ _ _).2 (hθ x hxO)⟩
  · rintro x ⟨hx, hpos⟩
    refine ⟨hK' x hx, ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      have e : θ 0 = 0 := map_zero θ
      have : (⟨θ 0, hK' 0 hx⟩ : K') = 0 := Subtype.ext e
      rw [this, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
    have hxO : x ∈ O := (hOμ x hx).1 hpos.le
    have hm : (⟨x, hxO⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal]
      rintro ⟨w, hw⟩
      have hinvO : x⁻¹ ∈ O := by
        have e := congrArg (fun z : O => (z : E)) w.mul_inv
        simp only [hw, Subalgebra.coe_mul, OneMemClass.coe_one] at e
        have e2 : (((w⁻¹ : Oˣ) : O) : E) = x⁻¹ := eq_inv_of_mul_eq_one_right e
        rw [← e2]; exact ((w⁻¹ : Oˣ) : O).2
      have hk := key x hx hx0
      have hle : 0 ≤ μ ⟨x⁻¹, inv_mem hx⟩ := (hOμ _ _).2 hinvO
      have : 0 < μ ⟨x, hx⟩ + μ ⟨x⁻¹, inv_mem hx⟩ := add_pos_of_pos_of_nonneg hpos hle
      rw [hk] at this; exact lt_irrefl _ this
    obtain ⟨hy, hym⟩ := hθm x hxO hm
    exact pos_of _ _ hy hym

end GenJ4

end Foliation.AllRanks.Global.FieldCriterion
