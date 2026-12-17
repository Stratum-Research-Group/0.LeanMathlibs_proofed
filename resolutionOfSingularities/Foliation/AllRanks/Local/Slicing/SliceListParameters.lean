import Foliation.AllRanks.Local.Slicing.SliceListLift
import Foliation.AllRanks.Local.TowerCharts.ResidueCoordinatesInBaseField

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceChartParamsMemSliceField : SliceChartParamsMemSliceField k Ω := by
  intro n ρ E _ _ D P Q hQ j
  obtain ⟨-, -, -, -, -, -, -, -, -, hV, -, hR, -⟩ := hQ
  exact TowerCharts.tt_mem_K hV.toIsValidWithoutGoodOrDensity hR j

end Foliation.AllRanks.Local.Slicing
