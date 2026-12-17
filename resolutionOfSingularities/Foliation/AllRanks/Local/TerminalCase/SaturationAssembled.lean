import Foliation.AllRanks.Local.TerminalCase.SaturationAlongBoundary
import Foliation.AllRanks.Local.TerminalCase.DerivationsSpanFE
import Foliation.AllRanks.Local.TerminalCase.SaturationAtHeightOnePrimes

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem saturationAlongBoundary_of_taylor (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hTay : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E)) :
    SaturationAlongBoundary (k := k) (Ω := Ω) (E := E) :=
  saturationAlongBoundary_of_inputs hL9 foliationSpannedByFrame hTay

theorem saturation_of_taylor (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hP6 : FrameSpanIsSG (k := k) (Ω := Ω) (E := E))
    (hTay : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E)) : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E) :=
  saturation_of_inputs hL9 hP6 (saturationAlongBoundary_of_taylor hL9 hTay) coeff_mem_localization_at_height_one_off_boundary

theorem saturation_of_saturationAlongBoundary (hL9 : FrameSpanFree (k := k) (Ω := Ω) (E := E)) (hP6 : FrameSpanIsSG (k := k) (Ω := Ω) (E := E))
    (hR4 : SaturationAlongBoundary (k := k) (Ω := Ω) (E := E)) : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E) :=
  saturation_of_inputs hL9 hP6 hR4 coeff_mem_localization_at_height_one_off_boundary

end Foliation.AllRanks.Local.TerminalCase
