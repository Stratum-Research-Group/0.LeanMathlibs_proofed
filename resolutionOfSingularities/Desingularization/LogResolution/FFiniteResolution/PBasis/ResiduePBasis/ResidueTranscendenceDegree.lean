import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResiduePBasis
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {κ : Type u} [Field κ] [Algebra κ K]
  [Algebra κ v.valuationSubring] [IsScalarTower κ v.valuationSubring K]

theorem algebraicIndependentResidues_iff {m : ℕ} (W : Fin m → v.valuationSubring) :
    Desingularization.AlgebraicIndependentResidues κ v (fun i => (W i : K)) ↔
      AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)) := by
  have e1 : ∀ P : MvPolynomial (Fin m) κ,
      MvPolynomial.aeval (fun i => (W i : K)) P = ((MvPolynomial.aeval W P : v.valuationSubring) : K) := by
    intro P
    exact MvPolynomial.aeval_algebraMap_apply K W P
  have e2 : ∀ P : MvPolynomial (Fin m) κ,
      MvPolynomial.aeval (fun i => residue v.valuationSubring (W i)) P =
        residue v.valuationSubring (MvPolynomial.aeval W P) := by
    intro P
    have := MvPolynomial.aeval_algebraMap_apply (ResidueField v.valuationSubring) W P
    rw [ResidueField.algebraMap_eq] at this
    exact this
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [e1] at h1
    rw [e2, residue_eq_zero_iff] at hP
    exact (lt_irrefl _ (h1 ▸ hP))
  · intro h P hne
    rw [e1]
    refine le_antisymm (MvPolynomial.aeval W P).2 (not_lt.1 fun hlt => hne (h P ?_))
    rw [e2, residue_eq_zero_iff]
    exact hlt

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {κ : Type u} [Field κ] [Algebra κ K]
  [Algebra κ v.valuationSubring] [IsScalarTower κ v.valuationSubring K]

theorem isAlgebraic_residueField_of_maximal {m : ℕ} (W : Fin m → v.valuationSubring)
    (hW : AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)))
    (hmax : ∀ W' : Fin (m + 1) → v.valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue v.valuationSubring (W' i))) :
    Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i => residue v.valuationSubring (W i)))
      (ResidueField v.valuationSubring) := by
  constructor
  intro y
  by_contra hy
  obtain ⟨g, rfl⟩ := residue_surjective (R := v.valuationSubring) y
  have h1 : AlgebraicIndependent κ (fun o : Option (Fin m) =>
      Option.elim o (residue v.valuationSubring g) (fun i => residue v.valuationSubring (W i))) :=
    (AlgebraicIndependent.option_iff_transcendental hW _).2 hy
  apply hmax (Fin.cons g W)
  have := h1.comp (finSuccEquiv m) (finSuccEquiv m).injective
  convert this using 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem trdeg_eq_of_maximal_algebraicIndependent {m : ℕ} (W : Fin m → v.valuationSubring)
    (hW : AlgebraicIndependent κ (fun i => residue v.valuationSubring (W i)))
    (hmax : ∀ W' : Fin (m + 1) → v.valuationSubring,
      ¬ AlgebraicIndependent κ (fun i => residue v.valuationSubring (W' i)))
    (k1 : IntermediateField κ (ResidueField v.valuationSubring))
    (hk1 : ∀ i, residue v.valuationSubring (W i) ∈ k1) :
    Algebra.trdeg κ k1 = m := by
  have := isAlgebraic_residueField_of_maximal v W hW hmax
  apply le_antisymm
  · calc Algebra.trdeg κ k1 ≤ Algebra.trdeg κ (ResidueField v.valuationSubring) :=
          trdeg_le_of_injective k1.val Subtype.val_injective
      _ ≤ Cardinal.mk (Set.range fun i => residue v.valuationSubring (W i)) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk κ _
      _ ≤ m := by
          have := Cardinal.mk_range_le_lift (f := fun i => residue v.valuationSubring (W i))
          simpa using this
  · have h2 : AlgebraicIndependent κ (fun i => (⟨residue v.valuationSubring (W i), hk1 i⟩ : k1)) :=
      AlgebraicIndependent.of_comp k1.val hW
    have := h2.lift_cardinalMk_le_trdeg
    simpa using this

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
