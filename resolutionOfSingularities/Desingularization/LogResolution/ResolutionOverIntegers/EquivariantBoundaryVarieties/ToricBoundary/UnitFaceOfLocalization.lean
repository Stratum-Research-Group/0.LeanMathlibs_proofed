import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceCharacter
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A A' : Subalgebra k K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem le_of_eq_adjoin_union_unitMonomial (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) : A ≤ A' := by
  rw [hA']
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem unitMonomial_mem_of_eq_adjoin (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) {q : Fin r → ℤ}
    (hq : q ∈ Q') : unitMonomial e q ∈ A' := by
  rw [hA']
  exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

def unitFaceOfLocalization (A' : Subalgebra k K) (P' : Ideal A') (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) : Set (Fin r → ℤ) :=
  {q | q ∈ Q' ∧ IsUnitIn (localizationAt A' P') (unitMonomial e q)}

variable (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P : Ideal A} (hP : P.IsPrime) {P' : Ideal A'} (hP' : P'.IsPrime) (hRR' : localizationAt A P ≤ localizationAt A' P')

include hA' in
theorem faceOf_unitExponents : IsFace Q' (unitFaceOfLocalization A' P' e Q') :=
  isFace_setOf_isUnitIn_unitMonomial (localizationAt A' P') e Q' (fun q hq => le_localizationAt A' P' (unitMonomial_mem_of_eq_adjoin hA' hq))

include hA' hP hP' hRR' in
theorem localizationAt_le_localizationAt_contractIdeal : localizationAt A P ≤ localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := by
  apply localizationAt_le_of_inv_mem hP (le_localizationAt _ _)
  intro b hb
  have h1 : IsUnitIn (localizationAt A' P') (b : K) := isUnitIn_of_le hRR' ((isUnitIn_localizationAt_iff hP b).2 hb)
  have h2 : b ∉ contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P' := by
    rw [mem_contractIdeal_iff _ hP']
    exact not_not.2 h1
  exact inv_mem_localizationAt b h2

include hA' hP' in
theorem localizationAt_contractIdeal_le_localizationAt : localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') ≤ localizationAt A' P' := by
  apply localizationAt_le_of_inv_mem (contractIdeal_isPrime _ hP') (le_trans (le_of_eq_adjoin_union_unitMonomial hA') (le_localizationAt _ _))
  intro b hb
  rw [mem_contractIdeal_iff _ hP', not_not] at hb
  exact hb.2.2

include hA' hP' in
theorem isUnitIn_localizationAt_contractIdeal_iff {a : A} : IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (a : K) ↔ IsUnitIn (localizationAt A' P') (a : K) := by
  rw [isUnitIn_localizationAt_iff (contractIdeal_isPrime _ hP'), mem_contractIdeal_iff _ hP', not_not]

include hA' hP hP' hRR' in
theorem contractIdeal_le : contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P' ≤ P := by
  intro a ha
  by_contra hn
  rw [mem_contractIdeal_iff _ hP'] at ha
  exact ha (isUnitIn_of_le hRR' ((isUnitIn_localizationAt_iff hP a).2 hn))

include hA' hP' in
theorem unitMonomial_mem_localizationAt_of_mem_span {w : Fin r → ℤ} (hw : w ∈ Submodule.span ℤ (unitFaceOfLocalization A' P' e Q')) : unitMonomial e w ∈ localizationAt A' P' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_sub_of_mem_span (faceOf_unitExponents hA') hw
  rw [unitMonomial_sub, div_eq_mul_inv]
  exact (localizationAt A' P').mul_mem ha.2.1 hb.2.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
