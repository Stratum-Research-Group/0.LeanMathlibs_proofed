import Foliation.AllRanks.Local.Slicing.PowerSeriesEvalUltrametric

universe u

open MvPowerSeries Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Uniq

variable {k : Type*} [Field k] [CharZero k] {V : Type} [Fintype V] {κ : Type*} [Field κ] [Algebra k κ]

structure IsSliceFlow (Φ : MvPowerSeries V κ → MvPowerSeries V κ)
    (Vh : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (uth : MvPowerSeries V κ)
    (S : Set (MvPowerSeries V κ)) : Prop where
  map_add : ∀ f g, Φ (f + g) = Φ f + Φ g
  map_mem_pow : ∀ (N : ℕ) f, f ∈ varsIdeal V κ ^ N → Φ f ∈ varsIdeal V κ ^ N
  map_eq_self_of_derivation_eq_zero : ∀ f, Vh f = 0 → Φ f = f
  taylor : ∀ f (N : ℕ), f - ∑ j ∈ Finset.range N,
    C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j ∈ Ideal.span {uth} ^ N
  sliceParameter_mem : uth ∈ varsIdeal V κ
  dense : ∀ g (M : ℕ), ∃ s ∈ S, g - s ∈ varsIdeal V κ ^ M

variable {Φ : MvPowerSeries V κ → MvPowerSeries V κ} {Vh : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)}
  {uth : MvPowerSeries V κ} {S : Set (MvPowerSeries V κ)}

theorem IsSliceFlow.map_sub (hF : IsSliceFlow Φ Vh uth S) (f g : MvPowerSeries V κ) : Φ (f - g) = Φ f - Φ g := by
  have := hF.map_add (f - g) g
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem IsSliceFlow.map_inv_factorial (hF : IsSliceFlow Φ Vh uth S) (j : ℕ) :
    Φ (C ((Nat.factorial j : κ))⁻¹) = C ((Nat.factorial j : κ))⁻¹ := by
  apply hF.map_eq_self_of_derivation_eq_zero
  have e : (C ((Nat.factorial j : κ))⁻¹ : MvPowerSeries V κ) =
      algebraMap k (MvPowerSeries V κ) ((Nat.factorial j : k))⁻¹ := by
    rw [MvPowerSeries.algebraMap_apply, map_inv₀ (algebraMap k κ), map_natCast]
  rw [e]; exact Vh.map_algebraMap _

theorem IsSliceFlow.span_pow_le (hF : IsSliceFlow Φ Vh uth S) (N : ℕ) : Ideal.span {uth} ^ N ≤ varsIdeal V κ ^ N :=
  Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hF.sliceParameter_mem) N

theorem ringHom_eq_of_isSliceFlow (hF : IsSliceFlow Φ Vh uth S) {W : Type*} [Fintype W] {κ₂ : Type*} [Field κ₂]
    (β1 β2 : MvPowerSeries V κ →+* MvPowerSeries W κ₂) (h1 : IsAdicContinuous β1) (h2 : IsAdicContinuous β2)
    (hS : ∀ s ∈ S, β1 (Φ s) = β2 (Φ s)) (hu : β1 uth = β2 uth) : β1 = β2 := by
  have step1 : ∀ g, β1 (Φ g) = β2 (Φ g) := by
    intro g
    apply eq_of_forall_sub_mem_varsIdeal_pow
    intro N
    obtain ⟨M1, hM1⟩ := h1 N
    obtain ⟨M2, hM2⟩ := h2 N
    obtain ⟨s, hs, hgs⟩ := hF.dense g (max M1 M2)
    have hd := hF.map_mem_pow _ _ hgs
    rw [hF.map_sub] at hd
    have e : β1 (Φ g) - β2 (Φ g) = β1 (Φ g - Φ s) - β2 (Φ g - Φ s) + (β1 (Φ s) - β2 (Φ s)) := by
      rw [map_sub, map_sub]; ring
    rw [e, hS s hs, sub_self, add_zero]
    exact sub_mem (hM1 _ (Ideal.pow_le_pow_right (le_max_left _ _) hd))
      (hM2 _ (Ideal.pow_le_pow_right (le_max_right _ _) hd))
  have step2 : ∀ j : ℕ, β1 (C ((Nat.factorial j : κ))⁻¹) = β2 (C ((Nat.factorial j : κ))⁻¹) := by
    intro j; rw [← hF.map_inv_factorial j]; exact step1 _
  ext1 f
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨M1, hM1⟩ := h1 N
  obtain ⟨M2, hM2⟩ := h2 N
  set M := max M1 M2
  have ht := hF.span_pow_le M (hF.taylor f M)
  have hT : β1 (∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) =
      β2 (∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) := by
    simp only [map_sum, map_mul, map_pow, step1, step2, hu]
  have e : β1 f - β2 f = β1 (f - ∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) -
      β2 (f - ∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) := by
    rw [map_sub, map_sub, hT]; ring
  rw [e]
  exact sub_mem (hM1 _ (Ideal.pow_le_pow_right (le_max_left _ _) ht))
    (hM2 _ (Ideal.pow_le_pow_right (le_max_right _ _) ht))

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sub_lt_of_norm_lt {a b : Ω} {ε : ℝ} (ha : ‖a‖ < ε) (hb : ‖b‖ < ε) : ‖a - b‖ < ε := by
  have := IsUltrametricDist.norm_add_le_max a (-b)
  rw [norm_neg, ← sub_eq_add_neg] at this
  exact lt_of_le_of_lt this (max_lt ha hb)

theorem eq_of_forall_norm_sub_lt (a b : Ω) (h : ∀ ε : ℝ, 0 < ε → ‖a - b‖ < ε) : a = b := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact le_of_forall_pos_lt_add (fun ε hε => by rw [zero_add]; exact h ε hε)

theorem ringHom_eq_of_isSliceFlow_field (hF : IsSliceFlow Φ Vh uth S) (β1 β2 : MvPowerSeries V κ →+* Ω)
    (h1 : IsAdicContinuousToAmbient β1) (h2 : IsAdicContinuousToAmbient β2)
    (hS : ∀ s ∈ S, β1 (Φ s) = β2 (Φ s)) (hu : β1 uth = β2 uth) : β1 = β2 := by
  have step1 : ∀ g, β1 (Φ g) = β2 (Φ g) := by
    intro g
    refine eq_of_forall_norm_sub_lt _ _ (fun ε hε => ?_)
    obtain ⟨M1, hM1⟩ := h1 ε hε
    obtain ⟨M2, hM2⟩ := h2 ε hε
    obtain ⟨s, hs, hgs⟩ := hF.dense g (max M1 M2)
    have hd := hF.map_mem_pow _ _ hgs
    rw [hF.map_sub] at hd
    have e : β1 (Φ g) - β2 (Φ g) = β1 (Φ g - Φ s) - β2 (Φ g - Φ s) + (β1 (Φ s) - β2 (Φ s)) := by
      rw [map_sub, map_sub]; ring
    rw [e, hS s hs, sub_self, add_zero]
    exact norm_sub_lt_of_norm_lt (hM1 _ (Ideal.pow_le_pow_right (le_max_left _ _) hd))
      (hM2 _ (Ideal.pow_le_pow_right (le_max_right _ _) hd))
  have step2 : ∀ j : ℕ, β1 (C ((Nat.factorial j : κ))⁻¹) = β2 (C ((Nat.factorial j : κ))⁻¹) := by
    intro j; rw [← hF.map_inv_factorial j]; exact step1 _
  ext f
  refine eq_of_forall_norm_sub_lt _ _ (fun ε hε => ?_)
  obtain ⟨M1, hM1⟩ := h1 ε hε
  obtain ⟨M2, hM2⟩ := h2 ε hε
  set M := max M1 M2
  have ht := hF.span_pow_le M (hF.taylor f M)
  have hT : β1 (∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) =
      β2 (∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) := by
    simp only [map_sum, map_mul, map_pow, step1, step2, hu]
  have e : β1 f - β2 f = β1 (f - ∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) -
      β2 (f - ∑ j ∈ Finset.range M, C ((Nat.factorial j : κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j) := by
    rw [map_sub, map_sub, hT]; ring
  rw [e]
  exact norm_sub_lt_of_norm_lt (hM1 _ (Ideal.pow_le_pow_right (le_max_left _ _) ht))
    (hM2 _ (Ideal.pow_le_pow_right (le_max_right _ _) ht))

end Uniq

end Foliation.AllRanks.Local.Slicing
