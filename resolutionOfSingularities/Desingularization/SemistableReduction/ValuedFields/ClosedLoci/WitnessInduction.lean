import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.WitnessAmalgamation
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem witnessInduction_of_pointProperties_of_amalgamation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPt : PointProperties k p) (hAm : amalgamation.{u}) (hAmb : ambientAlgebraicClosure.{u}) : witnessInduction k p := by
  intro j P _ _ _ G β hPropertyDatum Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1 z hz
  constructor
  · obtain ⟨H, iH, uH, cH, aH, Om, ι₁, ι₂, x, hac, hcl, hiso, hmem, hag, hreal, hg⟩ :=
      GaussValuation.realization_spec hAmb Kh j hl0 hz
    refine ⟨{
      H := H
      domain := Om
      acyclic_domain := hac
      isClosed_domain := hcl
      ι₁ := ι₁
      ι₂ := ι₂
      iso := hiso
      mem := hmem
      agree := hag
      real := hreal
      x := x
      gauss := hg }⟩
  · intro m₀ r M b c R R' hW
    obtain ⟨ρ, s₀, -, -, hP⟩ := hPt j P G β hPropertyDatum Kh γ l L hKh hc hβ hl0 hl hγ0 hγ1
    refine GaussValuation.exists_witness_of_map L hl0 hAm ?_ R R' M b c hW
    intro H _ _ _ ι x hι hx
    exact (hP H ι x hι hx).2

end Desingularization.SemistableReduction.RegularModels.HullDynamics
