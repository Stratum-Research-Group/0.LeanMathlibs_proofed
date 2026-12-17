import Desingularization.SemistableReduction.InitialFrames.CommonDenominator

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

noncomputable abbrev adjoinSeparableClosure (B : Subfield P) {m : ℕ} (y : Fin m → P) : IntermediateField B P :=
  IntermediateField.adjoin B ((separableClosure B P : Set P) ∪ Set.range y)

noncomputable abbrev adjoinAlgebraicClosure (B : Subfield P) {m : ℕ} (y : Fin m → P) : IntermediateField (adjoinSeparableClosure B y) P :=
  IntermediateField.adjoin (adjoinSeparableClosure B y) (algebraicClosure B P : Set P)

theorem charP_of_algebra (p : ℕ) [CharP P p] {F : Type*} [Field F] [Algebra F P] : CharP F p :=
  (algebraMap F P).charP (algebraMap F P).injective p

theorem exists_pow_mem_separableClosure (p : ℕ) [Fact p.Prime] [CharP P p] (B : Subfield P) {x : P}
    (hx : x ∈ algebraicClosure B P) : ∃ n : ℕ, x ^ p ^ n ∈ separableClosure B P := by
  have : CharP B p := charP_of_algebra (P := P) p
  have hi : IsIntegral B x := (mem_algebraicClosure_iff.1 hx).isIntegral
  obtain ⟨n, g, hg, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hi) (Fact.out : p.Prime).ne_zero
  refine ⟨n, mem_separableClosure_iff.2 ?_⟩
  have h0 : aeval (x ^ p ^ n) g = 0 := by rw [← expand_aeval, hge, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd _ _ h0)

theorem minpoly_coeff_mem_adjoinSeparableClosure (p : ℕ) [Fact p.Prime] [CharP P p] (B : Subfield P) {m : ℕ} (y : Fin m → P) (t : P)
    (ht : IsSeparable (adjoinSeparableClosure B y) t) : ∀ i, ((minpoly (adjoinAlgebraicClosure B y) t).coeff i : P) ∈ adjoinSeparableClosure B y := by
  have : CharP (adjoinSeparableClosure B y) p := charP_of_algebra (P := P) p
  have : ExpChar (adjoinSeparableClosure B y) p := ExpChar.prime Fact.out
  have : IsPurelyInseparable (adjoinSeparableClosure B y) (adjoinAlgebraicClosure B y) := by
    refine (IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem
      (F := adjoinSeparableClosure B y) (E := P) (q := p)).2 fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_pow_mem_separableClosure p B hx
    exact ⟨n, ⟨⟨x ^ p ^ n, IntermediateField.subset_adjoin _ _ (Or.inl hn)⟩, rfl⟩⟩
  have := minpoly.map_eq_of_isSeparable_of_isPurelyInseparable (F := adjoinSeparableClosure B y) (E := adjoinAlgebraicClosure B y) t ht
  intro i
  rw [← this, coeff_map]
  exact ((minpoly (adjoinSeparableClosure B y) t).coeff i).2

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
