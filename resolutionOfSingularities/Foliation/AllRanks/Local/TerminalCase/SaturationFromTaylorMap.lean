import Foliation.AllRanks.Local.TerminalCase.SaturationGivenResidueFieldFinite
import Foliation.AllRanks.Local.TerminalCase.ChartResidueFieldFiniteProof

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem taylorTransfer : TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E) :=
  taylorTransfer_of_chartResidueFieldFinite chartResidueFieldFinite

theorem boundarySaturation : SaturationAlongBoundary (k := k) (Ω := Ω) (E := E) :=
  boundarySaturation_of_chartResidueFieldFinite chartResidueFieldFinite

theorem saturation_inter_Lambda_eq : FoliationSaturatedAtChart (k := k) (Ω := Ω) (E := E) :=
  saturation_of_chartResidueFieldFinite chartResidueFieldFinite

end Foliation.AllRanks.Local.TerminalCase
