import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AdjoinVariables
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | n + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin A n
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

noncomputable def mvPolynomialEquivAdjoin (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (A : Subalgebra k Kb) : MvPolynomial (Fin N) A ≃+* adjoinVars ι β A :=
  RingEquiv.ofBijective ((evalOfSubalgebraCoeffs ι β A).codRestrict (adjoinVars ι β A) fun Q => (mem_adjoinVars ι β A _).2 ⟨Q, rfl⟩)
    ⟨fun P Q h => evalOfSubalgebraCoeffs_injective ι β hind A (congrArg Subtype.val h), fun y => by
      obtain ⟨Q, hQ⟩ := (mem_adjoinVars ι β A y).1 y.2
      exact ⟨Q, Subtype.ext hQ⟩⟩

theorem fg_adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (hA : A.FG) : (adjoinVars ι β A).FG := by
  have h : adjoinVars ι β A = A.map ι ⊔ Algebra.adjoin k (Set.range β) := by
    rw [adjoinVars, Algebra.adjoin_union, ← AlgHom.map_adjoin, Algebra.adjoin_eq]
  classical
  rw [h]
  refine Subalgebra.FG.sup (Subalgebra.FG.map ι hA) ?_
  have hr : Set.range β = ((Finset.univ.image β : Finset K) : Set K) := by simp
  rw [hr]
  exact Subalgebra.fg_adjoin_finset _

theorem isAffineChart_adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (A : Subalgebra k Kb) (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (adjoinVars ι β A) := by
  have hfr : IsFractionSubalgebra (adjoinVars ι β A) := isFractionSubalgebra_adjoinVars ι β A hgen hA.2.1
  refine ⟨fg_adjoinVars ι β A hA.1, hfr, ?_⟩
  intro x hx
  have : IsIntegrallyClosed A := ((subalgebraSpec_properties k).chart hA).2.2.1
  have : IsIntegrallyClosed (MvPolynomial (Fin N) A) := isIntegrallyClosed_mvPolynomial_fin A N
  have : IsIntegrallyClosed (adjoinVars ι β A) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoin ι β hind A)
  have : IsFractionRing (adjoinVars ι β A) K := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hfr
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact y.2

theorem productChart_eq_localizationAway (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K) :
    productChart ι β A h = localizationAway (adjoinVars ι β A) h := by
  apply le_antisymm
  · rw [productChart, Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · rw [localizationAway, Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact (Algebra.adjoin_mono (Set.subset_union_left)) hx
    · exact Algebra.subset_adjoin (Or.inr hx)

theorem isAffineChart_productChart_and_spec_eq (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (A : Subalgebra k Kb) (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A)
    (h : K) (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (productChart ι β A h) ∧ spec (productChart ι β A h) = {R ∈ spec (adjoinVars ι β A) | IsUnitIn R h} := by
  rw [productChart_eq_localizationAway]
  exact (subalgebraSpec_properties k).away_chart (isAffineChart_adjoinVars ι β hind hgen A hA) hh h0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
