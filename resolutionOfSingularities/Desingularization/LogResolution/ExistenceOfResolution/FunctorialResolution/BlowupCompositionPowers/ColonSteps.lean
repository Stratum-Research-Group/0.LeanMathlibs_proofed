import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ReesFiltration
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ColonSteps
open Polynomial

universe u

section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mem_pow_sub_of_mul_mem_pow (I : Ideal A) {c : A} (hc : c ∈ nonZeroDivisors A) :
    ∃ h, ∀ m ≥ h, ∀ y, c * y ∈ I ^ m → y ∈ I ^ (m - h) := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (Ideal.span {c} : Submodule A A)
  refine ⟨k, fun m hm y hy => ?_⟩
  have h1 : c * y ∈ I ^ m • (⊤ : Submodule A A) ⊓ Ideal.span {c} := by
    refine ⟨?_, Ideal.mem_span_singleton.2 ⟨y, rfl⟩⟩
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]; exact hy
  rw [hk m hm] at h1
  have h2 : c * y ∈ I ^ (m - k) * Ideal.span {c} := by
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨z, hz, hzc⟩ := Ideal.mem_mul_span_singleton.1 h2
  have : z = y := by
    have h3 : (z - y) * c = 0 := by rw [sub_mul, hzc, mul_comm]; ring
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hc) _ h3)
  exact this ▸ hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_colon_pow_step (I : Ideal A) :
    ∃ N₀, ∀ j ≥ N₀, ∀ r ∈ I ^ j, (∀ x ∈ I, x * r ∈ I ^ (j + 2)) → r ∈ I ^ (j + 1) := by
  let E : ℕ → Ideal A := fun j => I ^ j ⊓ (I ^ (j + 2)).colon (I : Set A)
  have hmul : ∀ i j, I ^ i * E j ≤ E (i + j) := by
    intro i j
    rw [Submodule.mul_le]
    intro x hx r hr
    refine ⟨?_, ?_⟩
    · rw [pow_add]; exact Ideal.mul_mem_mul hx hr.1
    · show x * r ∈ Submodule.colon (I ^ (i + j + 2)) (I : Set A)
      rw [Submodule.mem_colon]
      intro s hs
      have := (Submodule.mem_colon.1 hr.2) s hs
      rw [smul_eq_mul] at this ⊢
      have h4 := Ideal.mul_mem_mul hx this
      rw [← pow_add, show i + (j + 2) = i + j + 2 by omega] at h4
      rw [show x * r * s = x * (r * s) by ring]; exact h4
  obtain ⟨D, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_filtration_stable I E (fun j => inf_le_left) hmul
  refine ⟨D + 1, fun j hj r hr hx => ?_⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hrE : r ∈ E (j' + 1) :=
    ⟨hr, Submodule.mem_colon.2 fun s hs => by rw [smul_eq_mul, mul_comm]; exact hx s hs⟩
  have h5 := hD j' (by omega) hrE
  have h6 : I * E j' ≤ I ^ (j' + 1 + 1) := by
    rw [Submodule.mul_le]
    intro x hx y hy
    have := (Submodule.mem_colon.1 hy.2) x hx
    rw [smul_eq_mul, mul_comm] at this; exact this
  exact h6 h5

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.mem_pow_of_mul_mem_pow_succ (I : Ideal A) {c : A} (hc : c ∈ nonZeroDivisors A) (hcI : c ∈ I) :
    ∃ m₀, ∀ m ≥ m₀, ∀ r, (∀ x ∈ I, x * r ∈ I ^ (m + 1)) → r ∈ I ^ m := by
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_mem_pow_sub_of_mul_mem_pow I hc
  obtain ⟨N₀, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.exists_colon_pow_step I
  refine ⟨N₀ + h, fun m hm r hr => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, m + 1 = s + h := ⟨m + 1 - h, by omega⟩
  have hsN : s ≥ N₀ + 1 := by omega
  have h0 : r ∈ I ^ s := by
    have := hh (m + 1) (by omega) r (hr c hcI)
    rwa [show m + 1 - h = s by omega] at this
  have key : ∀ t, s + t ≤ m → r ∈ I ^ (s + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have hrt := ih (by omega)
      have := hN (s + t) (by omega) r hrt
        (fun x hx => Ideal.pow_le_pow_right (by omega) (hr x hx))
      rwa [← add_assoc]
  by_cases hsm : s ≤ m
  · have := key (m - s) (by omega)
    rwa [show s + (m - s) = m by omega] at this
  · exact Ideal.pow_le_pow_right (by omega) h0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.ColonSteps
