import Desingularization.SemistableReduction.PthRootSeries.LinearPartIndependence
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {k M : Type u} [Field k] [Field M] [Algebra k M] {B : IntermediateField k M} {m : ℕ}

lemma isTranscendenceBasis_of_isSeparatingTranscendenceBasisOver {y : Fin m → M} (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) : IsTranscendenceBasis B y := by
  refine (hsep.1.isTranscendenceBasis_iff_isAlgebraic).2 ?_
  set K := IntermediateField.adjoin B (Set.range y)
  have hK : Algebra.IsAlgebraic K M := ⟨fun g => (hsep.2 g).isIntegral.isAlgebraic⟩
  open IntermediateField.algebraAdjoinAdjoin in
  exact Algebra.IsAlgebraic.trans (Algebra.adjoin B (Set.range y)) K M

theorem isAlgebraic_adjoin_update_of_algebraicIndependent {y : Fin m → M} (hsep : UniversalPolydiscs.IsSeparatingTranscendenceBasisOver B y) {a : Fin m} {f : M}
    (hind : AlgebraicIndependent B (Function.update y a f)) :
    Algebra.IsAlgebraic (IntermediateField.adjoin B (Set.range (Function.update y a f))) M := by
  have htb := isTranscendenceBasis_of_isSeparatingTranscendenceBasisOver hsep
  have h1 := htb.lift_cardinalMk_eq_trdeg
  have htb2 : IsTranscendenceBasis B (Function.update y a f) :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [← h1])
  exact htb2.isAlgebraic_field

end

section
variable {K M' : Type u} [Field K] [Field M'] [Algebra K M'] (F : IntermediateField K M')

theorem isSeparable_of_derivation_eq_zero {x : M'} (halg : IsAlgebraic F x)
    (hder : ∀ (N : Subfield M'), (∀ b ∈ F, b ∈ N) → x ∈ N → ∀ D : M' → M',
      IsDerivationOn (RingHom.id M') N D → (∀ b ∈ F, D b = 0) → D x = 0) : IsSeparable F x := by
  classical
  by_contra hns
  have hint : IsIntegral F x := halg.isIntegral
  have hq' : derivative (minpoly F x) = 0 := by
    by_contra h
    exact hns ((Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 h)
  set E := F⟮x⟯ with hE
  have hmem : ∀ n ∈ E, ∃ r : F[X], aeval x r = n := by
    intro n hn
    have : n ∈ E.toSubalgebra := hn
    rw [hE, adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  let D : M' → M' := fun n =>
    if h : ∃ r : F[X], aeval x r = n then aeval x (derivative h.choose) else 0
  have hD : ∀ r : F[X], D (aeval x r) = aeval x (derivative r) := by
    intro r
    have h : ∃ r' : F[X], aeval x r' = aeval x r := ⟨r, rfl⟩
    simp only [D, dif_pos h]
    have h0 : aeval x (h.choose - r) = 0 := by rw [map_sub, h.choose_spec, sub_self]
    obtain ⟨s, hs⟩ := minpoly.dvd F x h0
    have h1 : aeval x (derivative (h.choose - r)) = 0 := by
      rw [hs, derivative_mul, hq', zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
    rw [derivative_sub, map_sub, sub_eq_zero] at h1
    exact h1
  have hDer : IsDerivationOn (RingHom.id M') E.toSubfield D := by
    constructor
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := hmem a ha
      obtain ⟨s, rfl⟩ := hmem b hb
      rw [← map_add, hD, hD, hD, derivative_add, map_add]
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := hmem a ha
      obtain ⟨s, rfl⟩ := hmem b hb
      rw [← map_mul, hD, hD, hD, derivative_mul, map_add, map_mul, map_mul]
      simp only [RingHom.id_apply]
      ring
  have hx := hder E.toSubfield (fun b hb => E.algebraMap_mem ⟨b, hb⟩)
    (mem_adjoin_simple_self F x) D hDer (fun b hb => by
      have : b = aeval x (Polynomial.C (⟨b, hb⟩ : F)) := by rw [aeval_C]; rfl
      rw [this, hD, derivative_C, map_zero])
  have : D x = 1 := by
    have := hD Polynomial.X
    rw [aeval_X, derivative_X, map_one] at this
    exact this
  exact one_ne_zero (this.symm.trans hx)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
