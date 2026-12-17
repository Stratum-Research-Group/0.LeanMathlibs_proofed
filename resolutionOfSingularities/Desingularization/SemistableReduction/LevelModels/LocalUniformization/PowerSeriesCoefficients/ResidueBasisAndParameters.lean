import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ExistsResidueBasisAndParametersAtPoint : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (z ξ : Subalgebra vk.integer K)
    (π : IdealSheaf vk K), IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint z → MapsCoeffsInto τ z → IsGenericTranslate τ z ξ → π z ⊆ z → (∃ f ∈ π z, f ≠ 0) →
    π ξ = span ξ (π z) → (∀ f ∈ π z, HasCoeffsIn (radical z (π z)) (τ f)) →
    algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z → IsPrincipalAt π z → MapsCoeffsInto τ (π z) →
    algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (π ξ) →
  ∀ (c : LogCoordinates ξ (π ξ)) (e' : Fin c.r → Kˣ),
    (∀ q ∈ c.monoid, q.1 ≠ 0 → monomialTerm e' q ∈ monomials π z ∧ IsUnitIn ξ (monomialTerm c.e q / monomialTerm e' q) ∧ (IsUnitIn ξ (monomialTerm c.e q) ↔ IsUnitIn z (monomialTerm e' q))) →
  ∃ (d' : ℕ) (W' : Fin d' → K), IsResidueTranscendenceBasis z W' ∧
    (∀ f ∈ z, ∃ q : MvPolynomial (Option (Fin d')) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W') q ∈ nonunitsIn z ∧
      IsUnitIn z (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none q))) ∧
    d' ≤ c.c + c.d ∧ ∃ y' : Fin (c.c + c.d - d') → K,
      nonunitsIn z = span z ({f | ∃ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t ∧ f = monomialTerm e' q} ∪ Set.range y')

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
