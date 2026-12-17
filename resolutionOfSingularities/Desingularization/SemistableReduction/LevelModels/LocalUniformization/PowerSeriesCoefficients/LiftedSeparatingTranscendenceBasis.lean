import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecializationToPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

universe u

def ExistsLiftedSeparatingTranscendenceBasis {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K), IsPoint z →
  ∃ (d' : ℕ) (W' : Fin d' → K), IsResidueTranscendenceBasis z W' ∧
    ∀ f ∈ z, ∃ q : MvPolynomial (Option (Fin d')) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W') q ∈ nonunitsIn z ∧
      IsUnitIn z (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none q))

theorem existsLiftedSeparatingTranscendenceBasis (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed k] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) :
    ExistsLiftedSeparatingTranscendenceBasis vk := by
  intro K _ _ z hz
  obtain ⟨hloc, -, -, -, -, -, hess⟩ := hB.pt hz
  haveI : IsLocalRing z := hB.loc_iff.mp hloc
  haveI : Algebra.EssFiniteType vk.integer z := hess
  obtain ⟨d, W, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.exists_isResidueTranscendenceBasis_of_isAlgClosed z
  exact ⟨d, W, h1, h2⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
