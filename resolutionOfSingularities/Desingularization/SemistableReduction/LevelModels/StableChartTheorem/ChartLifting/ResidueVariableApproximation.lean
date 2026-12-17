import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.PositiveCharUniformization

theorem exists_sub_aeval_residueVar_mem_span (O : Type u) [CommRing O] (r c s : ℕ) (π : O) (z : SemistablePolynomialRing O r c s π) :
    ∃ Q : MvPolynomial (Fin s) O, z - MvPolynomial.aeval (SemistablePolynomialRing.residueVar O r c s π) Q ∈
      Ideal.span (Set.range (SemistablePolynomialRing.semistableVar O r c s π) ∪ Set.range (SemistablePolynomialRing.smallVar O r c s π)) := by
  set J := Ideal.span (Set.range (SemistablePolynomialRing.semistableVar O r c s π) ∪ Set.range (SemistablePolynomialRing.smallVar O r c s π)) with hJ
  have hx : ∀ i, SemistablePolynomialRing.semistableVar O r c s π i ∈ J := fun i => Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hy : ∀ j, SemistablePolynomialRing.smallVar O r c s π j ∈ J := fun j => Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  induction z using MvPolynomial.induction_on with
  | C t =>
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction P using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a, ?_⟩
      have : MvPolynomial.aeval (SemistablePolynomialRing.residueVar O r c s π) (MvPolynomial.C a : MvPolynomial (Fin s) O) =
          (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C a)) : SemistablePolynomialRing O r c s π) := by
        rw [MvPolynomial.aeval_C]; rfl
      rw [this, sub_self]; exact J.zero_mem
    | add P P' h h' =>
      obtain ⟨Q, hQ⟩ := h
      obtain ⟨Q', hQ'⟩ := h'
      refine ⟨Q + Q', ?_⟩
      simp only [RingHom.map_add,
        map_add (MvPolynomial.aeval (SemistablePolynomialRing.residueVar O r c s π) : MvPolynomial (Fin s) O →ₐ[O] _)]
      have := J.add_mem hQ hQ'
      convert this using 1; ring
    | mul_X P i _ =>
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, map_mul, map_mul]
      exact J.mul_mem_left _ (hx i)
  | add z z' h h' =>
    obtain ⟨Q, hQ⟩ := h
    obtain ⟨Q', hQ'⟩ := h'
    refine ⟨Q + Q', ?_⟩
    rw [map_add]
    have := J.add_mem hQ hQ'
    convert this using 1; ring
  | mul_X z n h =>
    obtain ⟨Q, hQ⟩ := h
    rcases n with j | l
    · exact ⟨0, by rw [map_zero, sub_zero]; exact J.mul_mem_left _ (hy j)⟩
    · refine ⟨Q * MvPolynomial.X l, ?_⟩
      rw [map_mul, MvPolynomial.aeval_X]
      have := J.mul_mem_right (SemistablePolynomialRing.residueVar O r c s π l) hQ
      convert this using 1
      rw [sub_mul]; rfl

end Desingularization.SemistableReduction.LevelSubrings
