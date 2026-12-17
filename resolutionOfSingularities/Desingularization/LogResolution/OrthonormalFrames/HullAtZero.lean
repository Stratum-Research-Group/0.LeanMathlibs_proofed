import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.CountableConjugateExpansions
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.PointEmbeddingRangeCard
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.ModelCoordinates

theorem hullAtZeroExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hLC : TaylorDataConjugate k p) (hFiberUniversalPolydisc : FiberIsPolydisc k p)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFH : FiberSystems.FiberSystemHomogeneous k) : HullAtZeroExists k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hfr hsj hbig hJ hsm hH3 hst E L Y hHH
  have : IsAlgClosed P := hbig.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hroot : ∀ x : P, ∃ y, y ^ p = x := fun x =>
    IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  obtain ⟨g, hgiso, hg⟩ := hLC K P v G ι n t s e' j hj S κ w β hv hfr hsj hbig hJ hsm hH3 hst E L Y
  obtain ⟨-, -, Ψ, -, -, hPo, -⟩ := hFiberUniversalPolydisc K E.Q v G L.η hfr.vff hfr.thick
    (fun g => (Y.iso g).trans (hv g)) (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y) n t s e' j hj Y.S hfr hsj E.big
  obtain ⟨H, hOv⟩ := hHH ⊤ L.η g Ψ (Or.inr rfl) hgiso hg hPo
  obtain ⟨lift, hl1, hl2, hl3⟩ := exists_lift_subst_taylor_eq_expansion hroot hVC (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) Y H
  refine ⟨⟨H, lift, hl1, hl2, hl3, ⟨Ψ, hOv, hPo⟩⟩, fun E' => ?_⟩
  exact exists_countable_set_of_conj_expansion hroot hD0 hSep hVC hFH (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p)) Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv
    hv hfr Y H Ψ hOv hPo E'

end Desingularization.LogResolution.DeckTransformations
