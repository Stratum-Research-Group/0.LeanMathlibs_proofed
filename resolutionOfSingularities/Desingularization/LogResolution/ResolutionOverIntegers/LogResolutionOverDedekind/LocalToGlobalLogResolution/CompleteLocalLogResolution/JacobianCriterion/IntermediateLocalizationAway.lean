import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.MvPolynomialExtension
open MvPolynomial
universe u
namespace Desingularization.LogResolution.JacobianResolution.IntermediateLocalization

structure IsIntermediateLocalizationAway {B B₂ : Type u} [CommRing B] [CommRing B₂] (β : B →+* B₂) (c : B) : Prop where
  ker : ∀ b, β b = 0 → ∃ n : ℕ, c ^ n * b = 0
  den : ∀ z, ∃ (n : ℕ) (r : B), β c ^ n * z = β r
  nzd : β c ∈ nonZeroDivisors B₂
  ft : β.FiniteType

theorem IsIntermediateLocalizationAway.map_mem_nonZeroDivisors_of_mem_nonZeroDivisors {B B₂ : Type u} [CommRing B] [CommRing B₂] {β : B →+* B₂} {c : B} (h : IsIntermediateLocalizationAway β c) {π : B}
    (hπ : π ∈ nonZeroDivisors B) : β π ∈ nonZeroDivisors B₂ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨n, r, hr⟩ := h.den z
  obtain ⟨j, hj⟩ := h.ker (r * π) (by rw [map_mul, ← hr, mul_assoc, hz, mul_zero])
  have h0 : c ^ j * r = 0 := (mem_nonZeroDivisors_iff_right.1 hπ) _ (by rw [mul_assoc]; exact hj)
  have : z * β c ^ (j + n) = 0 := by
    rw [pow_add, mul_comm, mul_assoc, hr, ← map_pow, ← map_mul, h0, map_zero]
  exact (mem_nonZeroDivisors_iff_right.1 (pow_mem h.nzd _)) _ this

theorem exists_prod_pow_mul_sub_C_mem {R : Type u} [CommRing R] {r : ℕ} (c y : Fin r → R) (I : Ideal (MvPolynomial (Fin r) R))
    (hI : ∀ k, C (c k) * X k - C (y k) ∈ I) (G : MvPolynomial (Fin r) R) :
    ∃ (d : ℕ) (a : R), C (∏ k, c k) ^ d * G - C a ∈ I := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, a, by simp⟩
  | add f g hf hg =>
    obtain ⟨d, a, ha⟩ := hf
    obtain ⟨e, b, hb⟩ := hg
    refine ⟨d + e, (∏ k, c k) ^ e * a + (∏ k, c k) ^ d * b, ?_⟩
    have := I.add_mem (I.mul_mem_left (C (∏ k, c k) ^ e) ha) (I.mul_mem_left (C (∏ k, c k) ^ d) hb)
    convert this using 1
    simp only [map_add, map_mul, map_pow]; ring
  | mul_X f k hf =>
    obtain ⟨d, a, ha⟩ := hf
    obtain ⟨w, hw⟩ : c k ∣ ∏ k, c k := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    refine ⟨d + 1, a * w * y k, ?_⟩
    have := I.add_mem (I.mul_mem_left (C (∏ k, c k) * X k) ha) (I.mul_mem_left (C (a * w)) (hI k))
    convert this using 1
    rw [hw]; simp only [map_mul]; ring

theorem exists_uniform_pow_mul_eq_zero_of_ker {E B₂ : Type u} [CommRing E] [IsNoetherianRing E] [CommRing B₂] (ψ : E →+* B₂) (π : E)
    (h : ∀ x, ψ x = 0 → ∃ n : ℕ, π ^ n * x = 0) : ∃ n : ℕ, ∀ x, ψ x = 0 → π ^ n * x = 0 := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker ψ) : (RingHom.ker ψ).FG)
  choose! f hf using h
  refine ⟨s.sup f, fun x hx => ?_⟩
  have hx' : x ∈ Submodule.span E (s : Set E) := hs ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    have h1 : ψ x = 0 := by
      have : x ∈ RingHom.ker ψ := hs ▸ Submodule.subset_span hx
      exact this
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := f) hx)
    rw [hj, add_comm, pow_add, mul_assoc, hf x h1, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

end Desingularization.LogResolution.JacobianResolution.IntermediateLocalization
