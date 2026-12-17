import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitRadiusHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace SpaceOpenInSelf

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  refine ⟨le_rfl, fun R hR => ?_⟩
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  refine ⟨A, hch A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

end SpaceOpenInSelf

theorem RhoCriteria.gaussPoint_exists (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hSpaceIsNormalizedBlowup : CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) : RhoCriteria.ExistsGaussPoint k := by
  intro A w hw
  exact (hGaussPointExistsUnique A.K A.j A.F A.space A.space A.c (hSpaceIsNormalizedBlowup A.K A.j A.F) (SpaceOpenInSelf.isOpenIn_self k A.F.var) A.F.inv w hw).1.exists

theorem RhoCriteria.gaussPoint_mem_tube (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hSpaceIsNormalizedBlowup : CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) : RhoCriteria.GaussPointMemTube k := by
  intro A w u hw hu
  exact ((hGaussPointExistsUnique A.K A.j A.F A.space A.space A.c (hSpaceIsNormalizedBlowup A.K A.j A.F) (SpaceOpenInSelf.isOpenIn_self k A.F.var) A.F.inv w hw).2 u hu).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
