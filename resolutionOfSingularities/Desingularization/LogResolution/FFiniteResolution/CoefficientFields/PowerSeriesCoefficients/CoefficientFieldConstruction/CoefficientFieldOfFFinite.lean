import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.CoefficientFieldApproximation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.TranscendenceDegreeBound
open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_coefficientField_trdeg_lt_of_isFFinite (hc : ThickLocalUniformization.IsCompleteValuation w) (κ : Subfield Ω) (L : IntermediateField κ Ω) (hκ : ThickLocalUniformization.IsFFinite κ p)
    (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) {θ : L →+* PowerSeries L} {ρ c : ℝ≥0} {A : Subalgebra κ L} {W : L}
    (hS : IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ ρ A.toSubring c) (hD : HasBoundedDualDerivations (Desingularization.restrict w L) θ ρ A)
    (hDv : DividesUpToIndexZero (Desingularization.restrict w L) θ ρ A.toSubring W)
    (hs : ∃ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s ∧ w (s : Ω) ≠ 1)
    (hm : ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → Desingularization.restrict w L (powerSeriesCoeff θ m (algebraMap κ L a)) * ρ ^ m ≤ c')
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) :
    ∃ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω),
      ρ' < 1 ∧ (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') ∧ IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧ Algebra.EssFiniteType κ' l ∧ Algebra.trdeg κ' l < Algebra.trdeg κ L ∧
      ((∀ c : κ', c ≠ 0 → Desingularization.restrict w l (algebraMap κ' l c) = 1) ∧ ∃ x : l, Desingularization.restrict w l x ≠ 0 ∧ Desingularization.restrict w l x ≠ 1) ∧
      ThickLocalUniformization.InValuationClosure w ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) (L : Set Ω) ∧
      ThickLocalUniformization.InValuationClosure w (L : Set Ω) ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) ∧
      (∀ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ThickLocalUniformization.IsThick p (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) ∧
      ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
  obtain ⟨κ', ι, ρ', l, h1, h2, h3, hE, hK1, h4, h5, h6, hTh, hPBl⟩ := exists_coefficientField_approx_of_essFiniteType hc κ L hL hS hDv hm hO hD.1
  obtain ⟨s, hsA, hs0, hs1⟩ := hs
  obtain ⟨t, htl, hts⟩ := h5 s hsA hs0
  have hs0' : (s : Ω) ≠ 0 := fun h => hs0.1 (Subtype.ext h)
  exact ⟨κ', ι, ρ', l, h1, h2, h3, isFFinite_of_ringEquiv ι hκ, hE, (haveI := hL.1; trdeg_lt_of_algebraicIndependent_lift hK1), restrict_algebraMap_eq_one_and_exists_ne_one l h3 hs0' hs1 htl hts,
    inValuationClosure_sup_adjoin L l W.2 h4, inValuationClosure_of_fraction_subalgebra L A _ hD.2.1 h6, h5, hTh, hPBl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
