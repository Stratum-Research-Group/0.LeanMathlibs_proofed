import Foliation.AllRanks.Local.TerminalCase.TaylorTransferAtTerminalChart
import Foliation.AllRanks.Local.TerminalCase.SaturationAssembled
import Foliation.AllRanks.Local.TerminalCase.LinearCoeffUniqueness
import Foliation.AllRanks.Local.TerminalCase.SimplicityAtClosedPoint

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem taylorTransfer_of_chartResidueFieldFinite (hFin : ChartResidueFieldFinite (k := k) (Ω := Ω) (E := E)) : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E) :=
  taylorTransfer_of terminalSpanFreeBracketClosed_holds isStronglyGood_closedPoint hFin

theorem boundarySaturation_of_chartResidueFieldFinite (hFin : ChartResidueFieldFinite (k := k) (Ω := Ω) (E := E)) : SaturationAlongBoundary (k := k) (Ω := Ω) (E := E) :=
  saturationAlongBoundary_of_taylor terminalSpanFreeBracketClosed_holds (taylorTransfer_of_chartResidueFieldFinite hFin)

theorem saturation_of_chartResidueFieldFinite (hFin : ChartResidueFieldFinite (k := k) (Ω := Ω) (E := E)) : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E) :=
  saturation_of_taylor terminalSpanFreeBracketClosed_holds isStronglyGood_closedPoint (taylorTransfer_of_chartResidueFieldFinite hFin)

end Foliation.AllRanks.Local.TerminalCase
