import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockFiberMembership
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem lInftyDist_valid : lInftyDist.{u} := BlockFibers.supNorm_bound

theorem exists_lift_to_finite_extension {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConj : StandardFormConjecture k p) (hBC : StandardBaseChange k p) (hLC : TowerLayerConjecture k p) (hTL : HullDynamics.towerOfExtensions.{u} p)
    (hU : HullDynamics.universalExtension.{u}) (hBK : blockCoeff k p) (hDP : deckPoints k p) : towerLayerAt k p :=
  BlockFibers.exists_lift_of hConj hBC hLC hTL hU
    (BlockFibers.mem_fiber_inv hTL (BlockFibers.mem_fiber_block hBK hDP lInftyDist_valid))

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
