import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DegreeZeroInRight
open scoped BigOperators
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
universe u

section
variable {R : Type*} [CommRing R] [IsDomain R] (b : R →+* R)

theorem sum_mul_pow_mul_pow_sub_ne_zero (f g : R) (hbf : b (b f) = b f) (hbg : b (b g) = b g) (hg0 : b g ≠ 0)
    (ht : f * b g - g * b f ≠ 0) (D : ℕ) (a : ℕ → R) (ha : ∀ j, b (a j) = a j)
    (hne : ∃ j ≤ D, a j ≠ 0) :
    ∑ j ∈ Finset.range (D + 1), a j * f ^ j * g ^ (D - j) ≠ 0 := by
  classical
  intro hsum
  have hPp : (RingHom.ker b).IsPrime := RingHom.ker_isPrime b
  have memP : ∀ x, x ∈ RingHom.ker b ↔ b x = 0 := fun x => RingHom.mem_ker
  let S := Localization.AtPrime (RingHom.ker b)
  let ι : R →+* S := algebraMap R S
  have hinj : Function.Injective ι :=
    IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker b))
  have hgU : IsUnit (ι g) := (IsLocalization.AtPrime.isUnit_to_map_iff S (RingHom.ker b) g).mpr (by
      show g ∉ RingHom.ker b
      rw [memP]; exact hg0)
  obtain ⟨gi, hgi⟩ : ∃ gi, ι g * gi = 1 := ⟨↑hgU.unit⁻¹, hgU.mul_val_inv⟩
  let T := b.eqLocus (RingHom.id R)
  let φ : T →+* S := ι.comp T.subtype
  let c : ℕ → T := fun j => ⟨a j * b g ^ (D - j), by
    show b (a j * b g ^ (D - j)) = a j * b g ^ (D - j)
    rw [map_mul, map_pow, ha, hbg]⟩
  let pp : T[X] := ∑ j ∈ Finset.range (D + 1), C (c j) * X ^ j
  have hpp : pp ≠ 0 := by
    obtain ⟨j₀, hj₀, ha₀⟩ := hne
    intro h0
    have hc : pp.coeff j₀ = c j₀ := by
      simp only [pp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀))]
    rw [h0, Polynomial.coeff_zero] at hc
    have : (c j₀ : R) = 0 := by rw [← hc]; rfl
    exact mul_ne_zero ha₀ (pow_ne_zero _ hg0) this
  let h' : S := ι (b g * f) * gi
  have E1 : ι g ^ D * eval₂ φ h' pp = ι (b g ^ D * ∑ j ∈ Finset.range (D + 1), a j * f ^ j * g ^ (D - j)) := by
    simp only [pp, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨e, he⟩ : ∃ e, D = e + j := ⟨D - j, by omega⟩
    have hDj : D - j = e := by omega
    show ι g ^ D * (ι (a j * b g ^ (D - j)) * h' ^ j) = _
    rw [hDj, he]
    simp only [h', map_mul, map_pow]
    have hgij : ι g ^ j * gi ^ j = 1 := by rw [← mul_pow, hgi, one_pow]
    linear_combination (ι (a j) * ι (b g) ^ (e + j) * ι f ^ j * ι g ^ e) * hgij
  have hg0' : ι g ≠ 0 := hgU.ne_zero
  have E1' : eval₂ φ h' pp = 0 := by
    rw [hsum, mul_zero, map_zero] at E1
    rcases mul_eq_zero.mp E1 with h | h
    · exact absurd h (pow_ne_zero _ hg0')
    · exact h
  let f0T : T := ⟨b f, hbf⟩
  let x : S := h' - ι (b f)
  let pp2 : T[X] := pp.comp (X + C f0T)
  have E2 : eval₂ φ x pp2 = 0 := by
    simp only [pp2, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have : x + φ f0T = h' := by simp only [x, φ, f0T]; exact sub_add_cancel _ _
    rw [this]; exact E1'
  have hpp2 : pp2 ≠ 0 := by
    intro h0
    apply hpp
    have : pp = pp2.comp (X - C f0T) := by
      simp only [pp2, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X]
    rw [this, h0, Polynomial.zero_comp]
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd pp2 hpp2 0
  rw [map_zero, sub_zero] at hq hnd
  have hq0 : q.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.mpr h)
  have hx : x * ι g = ι (f * b g - g * b f) := by
    simp only [x, h', map_mul, map_sub]
    linear_combination (ι (b g) * ι f) * hgi
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    exact ht (hinj (by rw [← hx, map_zero]))
  have htP : f * b g - g * b f ∈ RingHom.ker b := by
    rw [memP, map_sub, map_mul, map_mul, hbf, hbg]; ring
  have hxm : x ∈ IsLocalRing.maximalIdeal S := by
    have h1 : ι (f * b g - g * b f) ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker b) _).mpr htP
    have : x = x * ι g * gi := by rw [mul_assoc, hgi, mul_one]
    rw [this, hx]
    exact Ideal.mul_mem_right _ _ h1
  have E3 : eval₂ φ x q = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at E2
    rcases mul_eq_zero.mp E2 with h | h
    · exact absurd h (pow_ne_zero _ hxne)
    · exact h
  have E4 := congrArg (IsLocalRing.residue S) E3
  rw [Polynomial.hom_eval₂, (IsLocalRing.residue_eq_zero_iff x).mpr hxm, Polynomial.eval₂_at_zero] at E4
  change IsLocalRing.residue S (ι (q.coeff 0 : R)) = IsLocalRing.residue S 0 at E4
  rw [RingHom.map_zero] at E4
  have E5 : ι (q.coeff 0 : R) ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.residue_eq_zero_iff _).mp E4
  rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker b), memP] at E5
  have hfix : b (q.coeff 0 : R) = (q.coeff 0 : R) := (q.coeff 0).2
  apply hq0
  apply Subtype.ext
  rw [← hfix, E5]; rfl
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DegreeZeroInRight
