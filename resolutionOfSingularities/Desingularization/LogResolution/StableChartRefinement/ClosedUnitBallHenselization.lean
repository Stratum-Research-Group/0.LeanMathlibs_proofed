import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.StableChartRefinement.MovedGround.SharpClosure
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem apply_mem_henselizationOver {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [Algebra k Ω] {κg : Subfield Ω} (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I F a₀)
    (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (M : IntermediateField k Ω) (hM : ∀ z, π z ∈ M)
    (hg : IsGround gA) (hgκ : ∀ c ∈ gA, π c ∈ κg) :
    F π ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) M := by
  letI : Field gA := hg.1.toField
  have hf' := (IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hf
  show F π ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.sharpClosure (κg ⊓ M.toSubfield) M.toSubfield
  exact PushedHenselization.SharpClosure.apply_mem_sharpClosure hf' π hπ (κg ⊓ M.toSubfield) M.toSubfield
    (fun c => Subfield.mem_inf.2 ⟨hgκ c c.2, hM c⟩) hM

end Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
