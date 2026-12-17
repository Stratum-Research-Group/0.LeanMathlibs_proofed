import Foliation.AllRanks.Local.Slicing.SliceChartKummerGaloisLift
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.IndEtale.ChartRingNormal
import Foliation.AllRanks.Local.IndEtale.LiftingAlongIndEtale
namespace Foliation.AllRanks.Local.IndEtale end Foliation.AllRanks.Local.IndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.IndEtale.sliceChartMapCompatible_of_slice (h6 : SliceProperties k Ω) : SliceChartEmbeddingClause k Ω :=
  sliceChartEmbeddingClause_of_indEtale (IndEtale.chartRing_isIntegrallyClosed k Ω) IndEtale.existsUnique_lift_indEtale_henselian.{u} (IndEtale.injective_of_indEtale_of_injective_base k) IndEtale.lift_unique_of_residue_local.{u}
    (derivationAndFlowOnCompletion_holds k Ω) h6

end Foliation.AllRanks.Local.Slicing
