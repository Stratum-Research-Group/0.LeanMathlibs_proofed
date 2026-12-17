import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

theorem hasConstantNorm_jacobian_normalFormSeries {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hη : ∀ g, ‖η g‖ = v g) {G : GroundField p K v} {e' : ℕ} (hF : ValuedPBasisFrame k p v G t s e')
    (Y : DescentLevel p η t (j + 1) hj .flat) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β') := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsep := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF
  have h1 := (hBaseMapHomogeneous K P v G η hF.vff hF.thick hη hSm n t (j + 1) hj Y.S hbig hsep).2.1
  have h2 := hFI K P v G η hF.vff hF.thick hη hSm n t (j + 1) hj Y.S Y.w Y.β' hbig h1 Y.st
  exact h2.1

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
