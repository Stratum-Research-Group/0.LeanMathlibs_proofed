import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianPolynomialCoeffs
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

noncomputable def polynomialDerFamily {ι : Type} (d : ι → IntDerivation R) : Option ι → IntDerivation R[X] :=
  fun o => o.elim polynomialDerivative fun k => polynomialCoeffDer (d k)

theorem map_mk_eq_zero_iff (q : Ideal R) (z : R[X]) :
    z.map (Ideal.Quotient.mk q) = 0 ↔ ∀ n, z.coeff n ∈ q := by
  rw [Polynomial.ext_iff]
  simp [coeff_map, Ideal.Quotient.eq_zero_iff_mem]

theorem mem_of_coeff_mem_comap_C (Q : Ideal R[X]) (z : R[X]) (hz : ∀ n, z.coeff n ∈ Q.comap C) : z ∈ Q := by
  rw [← sum_fin_C_coeff_mul_X_pow_eq z (z.natDegree + 1) (fun n hn => coeff_eq_zero_of_natDegree_lt (by omega))]
  exact Q.sum_mem fun i _ => Q.mul_mem_right _ (hz i)

theorem exists_C_mul_eq_mul_add_natDegree_lt (q : Ideal R) [q.IsPrime] (g : R[X]) (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hg : (g.map (Ideal.Quotient.mk q)).natDegree = n₀) (hg0 : g.map (Ideal.Quotient.mk q) ≠ 0) :
    ∀ (N : ℕ) (z : R[X]), (z.map (Ideal.Quotient.mk q)).natDegree ≤ N →
      ∃ s ∉ q, ∃ c r : R[X], C s * z = c * g + r ∧
        (r.map (Ideal.Quotient.mk q) ≠ 0 → (r.map (Ideal.Quotient.mk q)).natDegree < n₀) := by
  set π := Ideal.Quotient.mk q
  have hℓ : g.coeff n₀ ∉ q := by
    intro h
    have : (g.map π).leadingCoeff = 0 := by
      rw [leadingCoeff, hg, coeff_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
    exact hg0 (leadingCoeff_eq_zero.1 this)
  intro N
  induction N with
  | zero =>
    intro z hz
    exact ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one q).2 h), 0, z,
      by simp, fun _ => by omega⟩
  | succ N ih =>
    intro z hz
    by_cases hlt : (z.map π).natDegree < n₀
    · exact ⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one q).2 h), 0, z,
        by simp, fun _ => hlt⟩
    push Not at hlt
    set k := (z.map π).natDegree with hk
    set a := z.coeff k
    set ℓ := g.coeff n₀
    set z₁ := C ℓ * z - C a * (X ^ (k - n₀) * g) with hz₁
    have hmap : z₁.map π = C (π ℓ) * z.map π - C (π a) * (X ^ (k - n₀) * g.map π) := by
      simp [hz₁, Polynomial.map_sub, Polynomial.map_mul]
    have hle : (z₁.map π).natDegree ≤ k := by
      rw [hmap]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans le_rfl) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      rw [natDegree_X_pow, hg]; omega
    have hck : (z₁.map π).coeff k = 0 := by
      rw [hmap, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show k - (k - n₀) = n₀ by omega, coeff_map, coeff_map]
      ring
    have hlt1 : (z₁.map π).natDegree ≤ N := by
      by_cases h0 : z₁.map π = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have : (z₁.map π).natDegree ≠ k := fun he => by
          have : (z₁.map π).leadingCoeff = 0 := by rw [leadingCoeff, he, hck]
          exact h0 (leadingCoeff_eq_zero.1 this)
        have : (z₁.map π).natDegree < k := lt_of_le_of_ne hle this
        omega
    obtain ⟨s₁, hs₁, c₁, r₁, he₁, hr₁⟩ := ih z₁ hlt1
    refine ⟨s₁ * ℓ, fun h => ?_, c₁ + C (s₁ * a) * X ^ (k - n₀), r₁, ?_, hr₁⟩
    · rcases (inferInstance : q.IsPrime).mem_or_mem h with h | h
      · exact hs₁ h
      · exact hℓ h
    · have : C (s₁ * ℓ) * z = C s₁ * z₁ + C (s₁ * a) * X ^ (k - n₀) * g := by
        rw [hz₁, C_mul, C_mul]; ring
      rw [this, he₁]; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
