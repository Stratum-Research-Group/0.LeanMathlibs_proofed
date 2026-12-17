import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CommonDenominator
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
open Polynomial

section
variable {P : Type u} [Field P]

noncomputable abbrev generatingSet (B : Subfield P) {m : ℕ} (y : Fin m → P) : IntermediateField B P :=
  IntermediateField.adjoin B ((separableClosure B P : Set P) ∪ Set.range y)

noncomputable abbrev additiveGroup (B : Subfield P) {m : ℕ} (y : Fin m → P) : IntermediateField (generatingSet B y) P :=
  IntermediateField.adjoin (generatingSet B y) (algebraicClosure B P : Set P)

theorem charP_subfield (p : ℕ) [CharP P p] {F : Type*} [Field F] [Algebra F P] : CharP F p :=
  (algebraMap F P).charP (algebraMap F P).injective p

theorem isSeparable_of_pow (p : ℕ) [Fact p.Prime] [CharP P p] (B : Subfield P) {x : P}
    (hx : x ∈ algebraicClosure B P) : ∃ n : ℕ, x ^ p ^ n ∈ separableClosure B P := by
  have : CharP B p := charP_subfield (P := P) p
  have hi : IsIntegral B x := (mem_algebraicClosure_iff.1 hx).isIntegral
  obtain ⟨n, g, hg, hge⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hi) (Fact.out : p.Prime).ne_zero
  refine ⟨n, mem_separableClosure_iff.2 ?_⟩
  have h0 : aeval (x ^ p ^ n) g = 0 := by rw [← expand_aeval, hge, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd _ _ h0)

theorem exists_separable_generator (p : ℕ) [Fact p.Prime] [CharP P p] (B : Subfield P) {m : ℕ} (y : Fin m → P) (t : P)
    (ht : IsSeparable (generatingSet B y) t) : ∀ i, ((minpoly (additiveGroup B y) t).coeff i : P) ∈ generatingSet B y := by
  have : CharP (generatingSet B y) p := charP_subfield (P := P) p
  have : ExpChar (generatingSet B y) p := ExpChar.prime Fact.out
  have : IsPurelyInseparable (generatingSet B y) (additiveGroup B y) := by
    refine (IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem
      (F := generatingSet B y) (E := P) (q := p)).2 fun x hx => ?_
    obtain ⟨n, hn⟩ := isSeparable_of_pow p B hx
    exact ⟨n, ⟨⟨x ^ p ^ n, IntermediateField.subset_adjoin _ _ (Or.inl hn)⟩, rfl⟩⟩
  have hm := minpoly.map_eq_of_isSeparable_of_isPurelyInseparable (F := generatingSet B y) (E := additiveGroup B y) t ht
  intro i
  rw [← hm, coeff_map]
  exact ((minpoly (generatingSet B y) t).coeff i).2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
