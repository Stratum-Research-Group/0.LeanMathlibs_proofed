import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.NoetherianStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.noetherianSpace_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y] [LocallyOfFiniteType f]
    [QuasiCompact f] : TopologicalSpace.NoetherianSpace X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.noetherianSpace_and_isClosed_stages (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TowerStagesNoetherianClosed.{u} p := by
  intro s T hT Vb B Jb hin i
  obtain ⟨G, -, h⟩ := hT.1 Vb B Jb hin
  obtain ⟨-, -, hprop, -, -, -, hcl, -⟩ := h i
  refine ⟨?_, hcl⟩
  have := Vb.lft
  have := Vb.qc
  have : IsLocallyNoetherian Vb.X := LocallyOfFiniteType.isLocallyNoetherian Vb.s
  have : CompactSpace Vb.X := QuasiCompact.compactSpace_of_compactSpace Vb.s
  have : IsNoetherian Vb.X := {}
  have := hprop
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.noetherianSpace_of_locallyOfFiniteType ((T Vb B Jb).p i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStages.NoetherianStages
