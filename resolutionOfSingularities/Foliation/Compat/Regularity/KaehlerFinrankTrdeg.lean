import Mathlib
open TensorProduct KaehlerDifferential Module

universe u
namespace Foliation.Compat.Regularity

theorem finrank_kaehler_and_free_of_mvPolynomial_equiv (k : Type u) [Field k] {ι : Type u} [Fintype ι] {P : Type u}
    [CommRing P] [Algebra k P] (e : MvPolynomial ι k ≃ₐ[k] P) :
    finrank P Ω[P⁄k] = Fintype.card ι ∧ Module.Free P Ω[P⁄k] := by
  classical
  letI : Algebra (MvPolynomial ι k) P := e.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) P :=
    IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  haveI : Algebra.FormallyEtale (MvPolynomial ι k) P :=
    Algebra.FormallyEtale.of_equiv (R := MvPolynomial ι k) (A := MvPolynomial ι k)
      { e.toRingEquiv with commutes' := fun _ => rfl }
  haveI : Nontrivial P := e.symm.toEquiv.nontrivial
  let b : Basis ι P Ω[P⁄k] :=
    (Algebra.TensorProduct.basis P (mvPolynomialBasis k ι)).map
      (tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) P)
  exact ⟨Module.finrank_eq_card_basis b, Module.Free.of_basis b⟩

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

open IntermediateField.algebraAdjoinAdjoin in
theorem finrank_kaehler_eq_trdeg [PerfectField k] [Algebra.EssFiniteType k L] :
    (finrank L Ω[L⁄k] : Cardinal.{u}) = Algebra.trdeg k L := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have hr : Set.range ((↑) : s → L) = (s : Set L) := by simp
  let e : MvPolynomial s k ≃ₐ[k] Algebra.adjoin k (s : Set L) :=
    hs.1.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (by rw [hr]))
  obtain ⟨h1, h2⟩ := finrank_kaehler_and_free_of_mvPolynomial_equiv k e
  haveI : Algebra.FormallyEtale (Algebra.adjoin k (s : Set L))
      (IntermediateField.adjoin k (s : Set L)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Algebra.adjoin k (s : Set L)))
  haveI : Algebra.FormallyEtale (IntermediateField.adjoin k (s : Set L)) L :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (Algebra.adjoin k (s : Set L)) L :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (s : Set L)) L
  rw [← (tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (s : Set L)) L).finrank_eq,
    Module.finrank_baseChange, h1, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

end Foliation.Compat.Regularity
