import Foliation.AllRanks.Local.Slicing.SliceChartKummerGaloisLift
import Foliation.AllRanks.Local.Slicing.LocalIndEtaleOverBase
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular
namespace Foliation.AllRanks.Local.IndEtale end Foliation.AllRanks.Local.IndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.IndEtale.chartRing_isIntegrallyClosed : ChartRingIntegrallyClosed k Ω := by
  intro E _ _ D C hC z hz hint
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hz
  have := chartRing_isRegularLocalRing C hC.isHenselizationAtOrigin
  have : IsIntegrallyClosed C.R := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing C.R
  exact div_mem_of_isIntegral_of_isIntegrallyClosed C.R ha hb hint

end Foliation.AllRanks.Local.Slicing
