import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.CompletedTaylorSeriesMap
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion

theorem existsNormalFormPBasis_of_baseMapHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hFI : FlatLevelEtaleInjective k p) : ExistsNormalFormPBasis k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr _ Y _ _ _
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hSm := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hB := (hBaseMapHomogeneous K P v G η hfr.vff hfr.thick hv hSm n t (j + 1) hj Y.S Y.T.big
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr)).2.1
  have hJ := (hFI K P v G η hfr.vff hfr.thick hv hSm n t (j + 1) hj Y.S Y.w Y.β' Y.T.big
    hB Y.st).1
  exact ⟨baseCoordImage Y, fun m => rfl, taylorImmediate_baseCoordImage Y, exists_eq_sum_evalMonomial_baseCoordImage_mul_pow Y (taylorImmediate_baseCoordImage Y) hJ⟩

end Desingularization.LogResolution.ArtinSchreierFlows
