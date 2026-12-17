import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.GoodNeighborhood
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.SpreadingGoodness
open AlgebraicGeometry CategoryTheory

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toric_good_at_spreads_to_neighborhood (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalSpreads.{u} p := by
  intro Tr κ δ E X hFb z _ hG
  obtain ⟨-, -, ⟨hD, -⟩, -⟩ := hFb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnbl⟩ := hD
  obtain ⟨B, b, ν, hb, hνb, hfin, hnorm, -⟩ := hnbl
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_centerSubscheme E
  have : LocallyOfFiniteType b :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b _ from hb)
  have : IsFinite ν := hfin
  have hπ : LocallyOfFiniteType X.D.πb := hνb ▸ inferInstance
  have := E.lft
  have : LocallyOfFiniteType (X.D.πb ≫ E.I.subschemeι ≫ E.s) := inferInstance
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toric_good_neighborhood_of_toric_good_at (X.D.πb ≫ E.I.subschemeι ≫ E.s) (fun x => (hnorm x).2) X.D.boundaryFunction z hG

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.SpreadingGoodness
