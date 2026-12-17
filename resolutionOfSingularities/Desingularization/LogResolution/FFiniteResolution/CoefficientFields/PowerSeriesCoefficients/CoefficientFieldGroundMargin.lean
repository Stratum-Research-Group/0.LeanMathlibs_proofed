import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ThickOfBoundedDerivation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.PBasisExtension
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.OrthogonalPBasis
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DerivationBounds
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
  {κ : Type u} [Field κ] [CharP κ p] [Algebra κ K] {A : Subalgebra κ K} {W : K}

theorem charP_fieldQuotient (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W) :
    letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); CharP (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) p := by
  letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)
  haveI : CharP (subalgebraOfSubring p A.toSubring) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) p, CharP.cast_eq_zero, map_zero]

theorem hasPDegree_fieldQuotient (hκ : ThickLocalUniformization.IsFFinite κ p) (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W)
    (hD : HasBoundedDualDerivations v θ ρ A) :
    letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ∃ n : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) n := by
  letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)
  haveI := charP_fieldQuotient hS hDv
  letI : Algebra κ (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) :=
    ((residueRingHom hS hDv).comp (algebraMap κ A)).toAlgebra
  haveI := hD.1
  let f : A →ₐ[κ] subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) :=
    { residueRingHom hS hDv with commutes' := fun _ => rfl }
  haveI : Algebra.EssFiniteType κ (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) :=
    Algebra.EssFiniteType.of_surjective f (residueRingHom_surjective hS hDv)
  obtain ⟨⟨e, he⟩, -⟩ := PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hκ
  obtain ⟨d, hd⟩ :=
    Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_essFiniteType κ (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)))
  exact ⟨e + d, PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ _ e d he hd⟩

theorem isThick_residueValuation (hκ : ThickLocalUniformization.IsFFinite κ p) (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0) (hDv : DividesUpToIndexZero v θ ρ A.toSubring W)
    (hD : HasBoundedDualDerivations v θ ρ A) : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ThickLocalUniformization.IsThick p (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) := by
  letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)
  haveI := charP_fieldQuotient hS hDv
  obtain ⟨n, t, ht⟩ := hasPDegree_fieldQuotient hκ hS hDv hD
  exact isThick_of_isPBasis_of_derivation_bounded (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) ht (derivation_bounded_residueValuation hS hDv hD)

theorem hasBoundedPBasisDecomposition_of_existsOrthogonalPBasis (hO : ExistsOrthogonalPBasis.{u} p) (hκ : ThickLocalUniformization.IsFFinite κ p) (hS : IsAlmostIterativeAtRadius v θ ρ A.toSubring c0)
    (hDv : DividesUpToIndexZero v θ ρ A.toSubring W) (hD : HasBoundedDualDerivations v θ ρ A) :
    letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) := by
  letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)
  haveI := charP_fieldQuotient hS hDv
  intro c hc
  exact hO _ (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) (isThick_residueValuation hκ hS hDv hD) (hasPDegree_fieldQuotient hκ hS hDv hD) c hc

end

variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem existsCoefficientFieldOfGroundMargin_of_existsOrthogonalPBasis (hO : ExistsOrthogonalPBasis.{u} p) (hc : ThickLocalUniformization.IsCompleteValuation w) : ExistsCoefficientFieldOfGroundMargin p Ω w := by
  intro κ L hκ hL _ θ ρ c A W hS hD hDv hs hm
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  have hOH := hasBoundedPBasisDecomposition_of_existsOrthogonalPBasis hO hκ hS hDv hD
  obtain ⟨κ', ι, ρ', l, h1, h2, h3, hF, hE, hK, hV, hC1, hC2, hI, hTh, n, u, hu, huL⟩ :=
    exists_coefficientField_trdeg_lt_of_isFFinite hc κ L hκ hL hS hD hDv hs hm hOH
  obtain ⟨m, τ, hτ, hPB⟩ := exists_isPBasis_sup_adjoin_of_isPBasis l (W : Ω) u hu
  refine ⟨κ', ι, ρ', l, h1, h2, h3, hF, ⟨hE, hV⟩, hTh (isThick_residueValuation hκ hS hDv hD), hK, hC1, hC2,
    ⟨m, τ, fun i => ?_, hPB⟩, hI⟩
  rcases hτ i with h | ⟨j, h⟩
  · rw [h]; exact W.2
  · rw [h]; exact huL j

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem existsOrthogonalPBasis : ExistsOrthogonalPBasis.{u} p :=
  OrthogonalPBasis.existsOrthogonalPBasis_of_existsCompleteAlgClosedIsometricExtension p (fun H _ _ v => Desingularization.LogResolution.ThickLocalUniformization.exists_isCompleteValuation_isAlgClosed_extension p H v) (inseparableRootFreeAndDerivBound p)

theorem existsCoefficientFieldOfGroundMargin_of_isCompleteValuation {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hc : ThickLocalUniformization.IsCompleteValuation w) :
    ExistsCoefficientFieldOfGroundMargin p Ω w :=
  CoefficientFields.existsCoefficientFieldOfGroundMargin_of_existsOrthogonalPBasis (existsOrthogonalPBasis p) hc

theorem forall_existsCoefficientFieldOfGroundMargin : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
    ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w :=
  fun _ _ _ _ w hc => existsCoefficientFieldOfGroundMargin_of_isCompleteValuation p w hc

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
