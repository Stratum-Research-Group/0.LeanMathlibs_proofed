import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.RealizationComparison
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem witnessIndependentOfRealization_of_graphPointsFiniteSeparated {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPt : GraphPointsFiniteSeparated k p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : WitnessIndependentOfRealization k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1 z hz
  constructor
  · obtain ⟨H, iH, uH, cH, aH, Om, ι₁, ι₂, x, hac, hcl, hiso, hmem, hag, hreal, hg⟩ :=
      GaussValuation.exists_isGaussPoint_of_mem_tensorSpectrum hAmb Kh j hl0 hz
    refine ⟨{
      H := H
      baseSubfield := Om
      isAlgClosed_baseSubfield := hac
      isClosed_baseSubfield := hcl
      ι₁ := ι₁
      ι₂ := ι₂
      iso := hiso
      mem := hmem
      agree := hag
      real := hreal
      x := x
      gauss := hg }⟩
  · intro m₀ r M b c R R' hW
    obtain ⟨ρ, s₀, -, -, hP⟩ := hPt j P G β hHomogeneousPolydisc Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1
    exact GaussValuation.witnessesDistLe_of_other_realization L hl0 hAm
      (fun H _ _ _ ι x hι hx => (hP H ι x hι hx).2) R R' M b c hW

end Desingularization.SemistableReduction.UniversalPolydiscs
