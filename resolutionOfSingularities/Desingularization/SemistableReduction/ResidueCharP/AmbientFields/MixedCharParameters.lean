import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientFieldStatements
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace TeichmullerExpansion

class TeichmullerSeries.Parameters (κ : Type u) [Field κ] where
  p : ℕ
  e : ℝ
  [prime : Fact p.Prime]
  e_pos : 0 < e
  [char : CharP κ p]
  [perf : PerfectRing κ p]
  [instNormedFieldModel : TeichmullerSeries.NormedFieldModel p e κ]
  [ultra : IsUltrametricDist (TeichmullerSeries p e κ)]

attribute [instance] TeichmullerSeries.Parameters.prime TeichmullerSeries.Parameters.char TeichmullerSeries.Parameters.perf TeichmullerSeries.Parameters.instNormedFieldModel TeichmullerSeries.Parameters.ultra

abbrev OfResidueField (κ : Type u) [Field κ] [TeichmullerSeries.Parameters κ] := TeichmullerSeries (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) κ

@[reducible] def TeichmullerSeries.Parameters.mkOfPos (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [TeichmullerSeries.NormedFieldModel p e κ]
    [IsUltrametricDist (TeichmullerSeries p e κ)] : TeichmullerSeries.Parameters κ := { p := p, e := e, e_pos := he }

end TeichmullerExpansion

end Desingularization.SemistableReduction.LevelIdeals
