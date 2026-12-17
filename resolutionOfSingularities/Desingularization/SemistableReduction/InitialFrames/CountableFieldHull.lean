import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.CountableNearbyPoints
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates

theorem exists_countableFullFieldHull {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinates k p) (hSep : Desingularization.SemistableReduction.ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hLC : TaylorDataPointConjugate k p) (hFiberUniversalPolydisc : FiberIsUniversalPolydisc k p)
    (hVC : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) : ExistsCountableFullFieldHull k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y hHH
  haveI : IsAlgClosed P := hbig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hroot : ∀ x : P, ∃ y, y ^ p = x := fun x =>
    IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  obtain ⟨g, hgiso, hg⟩ := hLC K P v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y
  obtain ⟨-, -, Ψ, -, -, hPo, -⟩ := hFiberUniversalPolydisc K E.Q v L.η hfr.vff hfr.thick
    (fun g => (Y.iso g).trans (hv g)) n t s j hj Y.S hfr hsj E.big
  obtain ⟨H, hOv⟩ := hHH ⊤ L.η g Ψ (Or.inr rfl) hgiso hg hPo
  obtain ⟨lift, hl1, hl2, hl3⟩ := exists_subst_taylor_eq_expansion hroot hVC hfr.sep Y H
  refine ⟨⟨H, lift, hl1, hl2, hl3, ⟨Ψ, hOv, hPo⟩⟩, fun E' => ?_⟩
  exact exists_countable_set_near_points_polydisc hroot hD0 hSep hVC hFH (Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p))
    Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv hv hfr Y H Ψ hOv hPo E'

end Desingularization.SemistableReduction.AffinoidFrames
