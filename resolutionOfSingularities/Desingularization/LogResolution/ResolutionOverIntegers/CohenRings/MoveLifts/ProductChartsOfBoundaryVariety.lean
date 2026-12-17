import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ModelGluingConditions

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

def productChart {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}
    (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K) : Subalgebra k K :=
  Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β ∪ {h⁻¹})

def ProductChartsFormBoundaryVariety (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra κ Kb] [Field K] [Algebra κ K] {j N : ℕ} (F : TorusVarietyWithBoundary κ Kb j)
    (ι : Kb →ₐ[κ] K) (β : Fin N → K) (w : Fin N → Fin j → ℤ) (S : Finset (Subalgebra κ Kb × K)),
    AlgebraicIndependent ι.fieldRange β →
    IntermediateField.adjoin κ (Set.range ι ∪ Set.range β) = ⊤ →
    S.Nonempty →
    (∀ Ah ∈ S, IsAffineChart Ah.1 ∧ F.G.IsGradedSubalgebra Ah.1 ∧ spec Ah.1 ⊆ F.X ∧ Ah.2 ≠ 0 ∧
      Ah.2 ∈ Algebra.adjoin κ ((ι '' (Ah.1 : Set Kb)) ∪ Set.range β) ∧
      ∃ P : MvPolynomial (Fin N) Kb, MvPolynomial.aeval β (MvPolynomial.map ι.toRingHom P) = Ah.2 ∧
        ∀ d ∈ P.support, ∃ l, P.coeff d ∈ F.G.pc l ∧ l + ∑ b, d b • w b = 0) →
    ∃ F' : TorusVarietyWithBoundary κ K j,
      F'.X = (⋃ Ah ∈ S, spec (productChart ι β Ah.1 Ah.2)) ∧
      (∀ l, ∀ f ∈ F.G.pc l, ι f ∈ F'.G.pc l) ∧ (∀ b, β b ∈ F'.G.pc (w b)) ∧
      (∀ R' ∈ F'.X, R'.comap ι ∈ F.X ∧
        F'.π R' = spanIn R' (ι '' F.π (R'.comap ι))) ∧
      (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F → Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
