import LargeCharacteristic.LimitLemma.Hasse.CentreLeibniz

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace ExpansionSmall

theorem ringHom_ext_of_filtration {R A : Type*} [CommRing R] [CommRing A] {n : ℕ}
    (F₁ F₂ : MvPowerSeries (Fin n) R →+* A) (I : ℕ → AddSubgroup A)
    (hC : ∀ a, F₁ (C a) = F₂ (C a)) (hX : ∀ j, F₁ (X j) = F₂ (X j))
    (h0 : ∀ g, F₁ g - F₂ g ∈ I 0)
    (hmul : ∀ N j x, x ∈ I N → F₂ (X j) * x ∈ I (N + 1))
    (hsep : ∀ x, (∀ N, x ∈ I N) → x = 0) : F₁ = F₂ := by
  have key : ∀ N g, F₁ g - F₂ g ∈ I N := by
    intro N
    induction N with
    | zero => exact h0
    | succ N ih =>
      intro g
      rw [HasseRing.eq_C_add_sum_X_mul_peel g]
      simp only [map_add, map_sum, map_mul, hC, hX]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine AddSubgroup.sum_mem _ fun j _ => ?_
      rw [← mul_sub]
      exact hmul N j _ (ih _)
  exact RingHom.ext fun g => sub_eq_zero.1 (hsep _ fun N => key N g)

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev Oint : Type u := integralClosure (PowerSeries S.k) S.K'

def Small (M : Ideal (Oint S)) (N : ℕ) : AddSubgroup S.BB where
  carrier := {F | ∀ c : Fin n →₀ ℕ, ∃ z ∈ M ^ (N - c.degree), (z : S.K') = coeff c F}
  zero_mem' := fun c => ⟨0, zero_mem _, by simp⟩
  add_mem' := fun {F G} hF hG c => by
    obtain ⟨z₁, h₁, e₁⟩ := hF c
    obtain ⟨z₂, h₂, e₂⟩ := hG c
    exact ⟨z₁ + z₂, add_mem h₁ h₂, by rw [map_add, ← e₁, ← e₂]; rfl⟩
  neg_mem' := fun {F} hF c => by
    obtain ⟨z, h, e⟩ := hF c
    exact ⟨-z, neg_mem h, by rw [map_neg, ← e]; rfl⟩

theorem mem_small_iff {M : Ideal (Oint S)} {N : ℕ} {F : S.BB} :
    F ∈ Small S M N ↔ ∀ c : Fin n →₀ ℕ, ∃ z ∈ M ^ (N - c.degree), (z : S.K') = coeff c F :=
  Iff.rfl

theorem mul_mem_small {M : Ideal (Oint S)} {a b : ℕ} {F G : S.BB} (hF : F ∈ Small S M a)
    (hG : G ∈ Small S M b) : F * G ∈ Small S M (a + b) := by
  classical
  rw [mem_small_iff] at hF hG ⊢
  choose zF hzF ezF using hF
  choose zG hzG ezG using hG
  intro c
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal c, zF x.1 * zG x.2,
    Ideal.sum_mem _ fun x hx => ?_, ?_⟩
  · have hdeg : x.1.degree + x.2.degree = c.degree := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [← hx, map_add]
    have h1 := Ideal.mul_mem_mul (hzF x.1) (hzG x.2)
    rw [← pow_add] at h1
    exact Ideal.pow_le_pow_right (by omega) h1
  · rw [coeff_mul]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ezF, ezG]

theorem small_antitone {M : Ideal (Oint S)} {a b : ℕ} (h : a ≤ b) : Small S M b ≤ Small S M a := by
  intro F hF
  rw [mem_small_iff] at hF ⊢
  intro c
  obtain ⟨z, hz, ez⟩ := hF c
  exact ⟨z, Ideal.pow_le_pow_right (Nat.sub_le_sub_right h _) hz, ez⟩

theorem eq_zero_of_forall_mem_small {M : Ideal (Oint S)} (hM : ⨅ i, M ^ i = ⊥) {F : S.BB}
    (hF : ∀ N, F ∈ Small S M N) : F = 0 := by
  ext c
  rw [map_zero]
  have hall : ∀ i : ℕ, ∃ z ∈ M ^ i, (z : S.K') = coeff c F := fun i => by
    obtain ⟨z, hz, ez⟩ := (mem_small_iff S).1 (hF (i + c.degree)) c
    rw [Nat.add_sub_cancel] at hz
    exact ⟨z, hz, ez⟩
  obtain ⟨z, -, ez⟩ := hall 0
  have hz : z ∈ ⨅ i, M ^ i := (Submodule.mem_iInf _).2 fun i => by
    obtain ⟨z', hz', ez'⟩ := hall i
    rwa [show z' = z from Subtype.ext (ez'.trans ez.symm)] at hz'
  rw [hM, Submodule.mem_bot] at hz
  rw [← ez, hz]
  simp

theorem C_mem_small_one {M : Ideal (Oint S)} {z : Oint S} (hz : z ∈ M) :
    (C (z : S.K') : S.BB) ∈ Small S M 1 := by
  classical
  rw [mem_small_iff]
  intro c
  rw [coeff_C]
  split_ifs with hc
  · subst hc
    exact ⟨z, by simpa using hz, rfl⟩
  · exact ⟨0, zero_mem _, by simp⟩

theorem X_mem_small_one (M : Ideal (Oint S)) (j : Fin n) : (X j : S.BB) ∈ Small S M 1 := by
  classical
  rw [mem_small_iff]
  intro c
  rw [coeff_X]
  split_ifs with hc
  · subst hc
    exact ⟨1, by simp, by simp⟩
  · exact ⟨0, zero_mem _, by simp⟩

theorem mem_small_zero_iff {M : Ideal (Oint S)} {F : S.BB} :
    F ∈ Small S M 0 ↔ ∀ c, IsIntegral (PowerSeries S.k) (coeff c F) := by
  rw [mem_small_iff]
  constructor
  · intro h c
    obtain ⟨z, -, ez⟩ := h c
    rw [← ez]
    exact (mem_integralClosure_iff _ _).1 z.2
  · intro h c
    exact ⟨⟨coeff c F, (mem_integralClosure_iff _ _).2 (h c)⟩, by simp, rfl⟩

theorem C_mem_small_zero (M : Ideal (Oint S)) (z : Oint S) :
    (C (z : S.K') : S.BB) ∈ Small S M 0 := by
  classical
  rw [mem_small_zero_iff]
  intro c
  rw [coeff_C]
  split_ifs
  · exact (mem_integralClosure_iff _ _).1 z.2
  · exact isIntegral_zero

theorem hasseDerivRing_mem_small_zero {M : Ideal (Oint S)} {F : S.BB} (hF : F ∈ Small S M 0)
    (μ : Fin n →₀ ℕ) : hasseDerivRing μ F ∈ Small S M 0 := by
  rw [mem_small_iff] at hF ⊢
  intro c
  obtain ⟨z, -, ez⟩ := hF (c + μ)
  refine ⟨(∏ s, (((c s + μ s).choose (μ s) : ℕ) : Oint S)) * z, by simp, ?_⟩
  rw [HasseRing.coeff_hasseDerivRing, ← ez]
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubringClass.coe_natCast]

end ExpansionSmall

end LimitLemma

end LargeCharacteristic

end
