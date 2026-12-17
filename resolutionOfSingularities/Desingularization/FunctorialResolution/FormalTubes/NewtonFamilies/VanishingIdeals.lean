import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.BorderedMinors
import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Factorization
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem vanishingIdeal_antitone (E : EtaleCoordinateChart F A) {m n : ℕ} (h : m ≤ n) : E.vanishingIdeal n ≤ E.vanishingIdeal m := by
  unfold EtaleCoordinateChart.vanishingIdeal
  apply Ideal.comap_mono
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ h

private theorem exists_sub_restriction_mem_span_pow (E : EtaleCoordinateChart F A) :
    ∀ (j : ℕ) (b : B), ∃ c : A, b - E.restriction c ∈ Ideal.span {F.parameter ^ j} := by
  intro j
  induction j with
  | zero => intro b; exact ⟨0, by simp⟩
  | succ j ih =>
    intro b
    obtain ⟨c, hc⟩ := ih b
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hc
    obtain ⟨c', hc'⟩ := E.surjective_mod_parameter d
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hc'
    refine ⟨c + c' * E.parameter ^ j, Ideal.mem_span_singleton'.2 ⟨f, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination F.parameter ^ j * hf + hd

theorem vanishingIdeal_le_sup_span_pow (E : EtaleCoordinateChart F A) {n L : ℕ} (h : n ≤ L) : E.vanishingIdeal n ≤ E.vanishingIdeal L ⊔ Ideal.span {E.parameter ^ n} := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro a ha
  have ha' : E.restriction a ∈ Ideal.span {F.parameter ^ n} := ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ha'
  obtain ⟨c, hc⟩ := exists_sub_restriction_mem_span_pow E j b
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hc
  have key : a - c * E.parameter ^ n ∈ E.vanishingIdeal (n + j) := by
    show E.restriction (a - c * E.parameter ^ n) ∈ Ideal.span {F.parameter ^ (n + j)}
    refine Ideal.mem_span_singleton'.2 ⟨d, ?_⟩
    rw [map_sub, map_mul, map_pow, E.restriction_parameter, ← hb]
    linear_combination F.parameter ^ n * hd
  have hsplit : a = (a - c * E.parameter ^ n) + c * E.parameter ^ n := by ring
  rw [hsplit]
  exact Submodule.add_mem_sup key (Ideal.mem_span_singleton'.2 ⟨c, rfl⟩)

theorem map_vanishingIdeal_mem_span_pow_of_jacobian (hK : PowMulMinorMemOfContact.{u}) (h₃ : ℕ) (hh₃ : AnnihilatesH1Cotangent F h₃) (E : EtaleCoordinateChart F A) (R : Type u) [CommRing R]
    [Algebra k R] (y₁ : A →ₐ[k] R) (gs : ℕ → Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (h₁ μ₀ M₄ : ℕ)
    (hR : IsAdicCompleteNonZeroDivisor R (y₁ E.parameter)) (hgs : ∀ L i, gs L i ∈ E.vanishingIdeal L)
    (hgy : ∀ L i, y₁ (gs L i) ∈ Ideal.span {y₁ E.parameter ^ L})
    (hdel : ∀ L, ∃ δL : R, y₁ (E.jacobianDet (gs L) J) * δL = y₁ E.parameter ^ h₁)
    (hM₄ : ∀ a ∈ E.vanishingIdeal M₄, y₁ a ∈ Ideal.span {y₁ E.parameter ^ μ₀}) (hμ₀ : h₁ + h₃ < μ₀) :
    ∀ n, ∀ a ∈ E.vanishingIdeal n, y₁ a ∈ Ideal.span {y₁ E.parameter ^ n} := by
  obtain ⟨e, he⟩ := hK k B A F h₃ hh₃ E
  have hTnz : y₁ E.parameter ∈ nonZeroDivisors R := by
    unfold IsAdicCompleteNonZeroDivisor at hR
    exact hR.1
  set T := y₁ E.parameter
  
  
  have step : ∀ m, M₄ ≤ m → e ≤ m → ∀ v, v + (h₁ + h₃) + e ≤ m →
      ∀ a ∈ E.vanishingIdeal m, T ^ v ∣ y₁ a := by
    intro m hm4 hme v
    refine Nat.strong_induction_on v ?_
    intro v ih hv a ha
    by_cases hvμ : v ≤ μ₀
    · have ha4 : a ∈ E.vanishingIdeal M₄ := vanishingIdeal_antitone E hm4 ha
      have h4 := hM₄ a ha4
      rw [Ideal.mem_span_singleton] at h4
      exact (pow_dvd_pow T hvμ).trans h4
    · rw [not_le] at hvμ
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      have ihw : ∀ b ∈ E.vanishingIdeal m, T ^ w ∣ y₁ b := ih w (by omega) (by omega)
      obtain ⟨δ, hδ⟩ := hdel m
      have hmem := he m hme (gs m) J (fun i => hgs m i) a ha
      have hle : Ideal.span (Set.range (gs m)) ⊔ E.vanishingIdeal m ^ 2 ⊔
          Ideal.span {E.parameter ^ (m - e)} ≤
            Ideal.comap y₁ (Ideal.span {T ^ (w + 1 + (h₁ + h₃))}) := by
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
          have hg := hgy m i
          rw [Ideal.mem_span_singleton] at hg
          exact (pow_dvd_pow T (by omega)).trans hg
        · rw [pow_two, Ideal.mul_le]
          intro x hx z hz
          rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul]
          have hxz := mul_dvd_mul (ihw x hx) (ihw z hz)
          rw [← pow_add] at hxz
          exact (pow_dvd_pow T (by omega)).trans hxz
        · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
            Ideal.mem_span_singleton, map_pow]
          exact pow_dvd_pow T (by omega)
      have h1 := hle hmem
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul, map_mul, map_pow] at h1
      have h2 : T ^ (w + 1 + (h₁ + h₃)) ∣ T ^ (h₁ + h₃) * y₁ a := by
        have hδ' := h1.mul_right δ
        have heq : T ^ h₃ * y₁ (E.jacobianDet (gs m) J) * y₁ a * δ = T ^ (h₁ + h₃) * y₁ a := by
          rw [pow_add]
          linear_combination (T ^ h₃ * y₁ a) * hδ
        rwa [heq] at hδ'
      obtain ⟨q, hq⟩ := h2
      refine ⟨q, ?_⟩
      have hc : T ^ (h₁ + h₃) ∈ nonZeroDivisors R := pow_mem hTnz _
      apply (mul_cancel_left_mem_nonZeroDivisors hc).1
      rw [hq]
      ring
  intro n a ha
  have hL : n ≤ n + (h₁ + h₃) + e + M₄ := by omega
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 (vanishingIdeal_le_sup_span_pow E hL ha)
  rw [Ideal.mem_span_singleton, map_add]
  refine dvd_add (step _ (by omega) (by omega) n (by omega) x hx) ?_
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul, map_pow]
  exact dvd_mul_left _ _

end

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
