import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ResidueRing
open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

lemma isSeparable_of_root (h : F[X]) (θ : L) (h0 : aeval θ h = 0) (hd : aeval θ (derivative h) ≠ 0) :
    IsSeparable F θ := by
  have hh : h ≠ 0 := by rintro rfl; simp at hd
  have hint : IsIntegral F θ := ⟨h * C h.leadingCoeff⁻¹, by
    refine Polynomial.monic_mul_leadingCoeff_inv hh, by simp [Polynomial.eval₂_mul, ← aeval_def, h0]⟩
  obtain ⟨k, hk⟩ := minpoly.dvd F θ h0
  have hd' : aeval θ (derivative h) = aeval θ (derivative (minpoly F θ)) * aeval θ k := by
    rw [hk, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hz
  rw [hz, map_zero, zero_mul] at hd'
  exact hd hd'

lemma mem_of_isSeparable_pow (p : ℕ) [ExpChar F p] (θ : L) (hsep : IsSeparable F θ) (e : ℕ)
    (hq : θ ^ p ^ e ∈ Set.range (algebraMap F L)) : θ ∈ Set.range (algebraMap F L) := by
  have h1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable F L hsep p e
  have h2 : IntermediateField.adjoin F {θ ^ p ^ e} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 hq)
  have h3 : θ ∈ IntermediateField.adjoin F {θ} := IntermediateField.mem_adjoin_simple_self F θ
  rw [h1, h2] at h3
  exact IntermediateField.mem_bot.1 h3

lemma mem_of_algebraic_adjoin (u : L) (hu : Transcendental F u) (y : L)
    (hy : y ∈ IntermediateField.adjoin F {u}) (halg : IsAlgebraic F y) :
    y ∈ Set.range (algebraMap F L) := by
  classical
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).1 hy
  by_cases hs : aeval u s = 0
  · exact ⟨0, by simp [hs]⟩
  by_contra hnot
  set y := aeval u r / aeval u s with hy
  let K := IntermediateField.adjoin F {y}
  have hKalg : Algebra.IsAlgebraic F K :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hyK : y ∈ K := IntermediateField.mem_adjoin_simple_self F y
  have hT : Transcendental K u := hu.extendScalars (R := F) (S := K)
  apply hT
  let Pol : K[X] := r.map (algebraMap F K) - C (⟨y, hyK⟩ : K) * s.map (algebraMap F K)
  refine ⟨Pol, ?_, ?_⟩
  · intro hP
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨i, hi⟩ : ∃ i, s.coeff i ≠ 0 := by
      by_contra hc; push Not at hc; exact hs0 (Polynomial.ext fun i => by simp [hc i])
    have hc := congrArg (fun q : K[X] => q.coeff i) hP
    simp only [Pol, coeff_sub, coeff_map, coeff_C_mul, coeff_zero] at hc
    have hc' := congrArg K.val hc
    rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, map_zero] at hc'
    have ey : K.val ⟨y, hyK⟩ = y := rfl
    rw [ey] at hc'
    apply hnot
    refine ⟨r.coeff i / s.coeff i, ?_⟩
    have hsi : algebraMap F L (s.coeff i) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (algebraMap F L).injective]
    rw [map_div₀]
    field_simp
    linear_combination hc'
  · have e : aeval u Pol = aeval u r - y * aeval u s := by
      simp only [Pol, map_sub, map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
      rfl
    rw [e, hy, div_mul_cancel₀ _ hs, sub_self]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
