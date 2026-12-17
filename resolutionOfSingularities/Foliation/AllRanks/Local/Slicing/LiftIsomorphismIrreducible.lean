import Foliation.AllRanks.Local.Slicing.Statements

set_option linter.style.longLine false

namespace Foliation.AllRanks.Local.Slicing

section

theorem exists_adjoinEquiv_irreducible_map {k A A' : Type*} [CommRing k] [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] {ι : Type*}
    {x : ι → A} {x' : ι → A'} (hx : AlgebraicIndependent k x) (hx' : AlgebraicIndependent k x')
    (Pol : Polynomial (Algebra.adjoin k (Set.range x))) (hP : Irreducible Pol) :
    ∃ φ : Algebra.adjoin k (Set.range x) ≃ₐ[k] Algebra.adjoin k (Set.range x'),
      (∀ l, φ ⟨x l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
        ⟨x' l, Algebra.subset_adjoin (Set.mem_range_self l)⟩) ∧
      Irreducible (Pol.map φ.toAlgHom.toRingHom) := by
  refine ⟨hx.aevalEquiv.symm.trans hx'.aevalEquiv, fun l => ?_, ?_⟩
  · have h1 : hx.aevalEquiv (MvPolynomial.X l) = ⟨x l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
      Subtype.ext ((hx.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _))
    have h2 : hx'.aevalEquiv (MvPolynomial.X l) = ⟨x' l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
      Subtype.ext ((hx'.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _))
    rw [AlgEquiv.trans_apply, ← h1, AlgEquiv.symm_apply_apply, h2]
  · have := hP.map (Polynomial.mapEquiv (hx.aevalEquiv.symm.trans hx'.aevalEquiv).toRingEquiv)
    rw [Polynomial.mapEquiv_apply] at this
    exact this

end

end Foliation.AllRanks.Local.Slicing
