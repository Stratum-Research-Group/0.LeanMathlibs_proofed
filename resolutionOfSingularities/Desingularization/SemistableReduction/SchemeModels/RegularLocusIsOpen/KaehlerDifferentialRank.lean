import Mathlib
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
open TensorProduct KaehlerDifferential Module

universe u
namespace Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen

theorem finrank_kaehlerDifferential_and_free_of_algEquiv_mvPolynomial (k : Type u) [Field k] {ι : Type u} [Fintype ι] {P : Type u}
    [CommRing P] [Algebra k P] (e : MvPolynomial ι k ≃ₐ[k] P) :
    finrank P Ω[P⁄k] = Fintype.card ι ∧ Module.Free P Ω[P⁄k] := by
  classical
  let : Algebra (MvPolynomial ι k) P := e.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) P :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : Algebra.FormallyEtale (MvPolynomial ι k) P := by
    let e' : MvPolynomial ι k ≃ₐ[MvPolynomial ι k] P := { e with commutes' := fun _ => rfl }
    exact Algebra.FormallyEtale.of_equiv e'
  have : Nontrivial P := e.injective.nontrivial
  let b := KaehlerDifferential.mvPolynomialBasis k ι
  have : Module.Free (MvPolynomial ι k) Ω[MvPolynomial ι k⁄k] := Module.Free.of_basis b
  let f := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial ι k) P
  refine ⟨?_, Module.Free.of_equiv f⟩
  rw [← f.finrank_eq, Module.finrank_baseChange, Module.finrank_eq_card_basis b]

variable (k L : Type u) [Field k] [Field L] [Algebra k L]

theorem finrank_kaehlerDifferential_eq_trdeg [PerfectField k] [Algebra.EssFiniteType k L] :
    (finrank L Ω[L⁄k] : Cardinal.{u}) = Algebra.trdeg k L := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have hA : Algebra.FormallyEtale (Algebra.adjoin k (s : Set L)) L := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have : Algebra.FormallyEtale (Algebra.adjoin k (s : Set L))
        (IntermediateField.adjoin k (s : Set L)) :=
      .of_isLocalization (nonZeroDivisors _)
    have : Algebra.FormallyEtale (IntermediateField.adjoin k (s : Set L)) L :=
      Algebra.FormallyEtale.of_isSeparable _ L
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact .comp _ (IntermediateField.adjoin k (s : Set L)) _
  have hrange : Set.range ((↑) : s → L) = (s : Set L) := by simp
  let e : MvPolynomial s k ≃ₐ[k] Algebra.adjoin k (s : Set L) :=
    hs.1.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (by rw [hrange]))
  obtain ⟨h1, hfree⟩ := finrank_kaehlerDifferential_and_free_of_algEquiv_mvPolynomial k e
  let f := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (s : Set L)) L
  rw [← f.finrank_eq, Module.finrank_baseChange, h1, ← hs.cardinalMk_eq_trdeg,
    Cardinal.mk_fintype]

end Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen
