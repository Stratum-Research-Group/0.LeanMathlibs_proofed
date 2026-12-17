import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeBoundaryRadical
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.GradedPiecesOfCubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeChartTowerConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.variable_mem_boundaryMonoid : ∀ (n : ℕ) (l : Fin n), ∀ R ∈ (T.X' n).F.X, (T.X' n).v l ∈ boundaryMonoid (T.X' n).F.π R
  | 0, l => l.elim0
  | n + 1, l => by
    intro R hR
    have hcube : R ∈ cube (T.X' n).F.X (T.X' n).F.π 1 (T.μ n) := by rw [← T.isCube n]; exact hR
    have hpi : (T.X' (n+1)).F.π R = pullToExtension (T.X' n).F.X (T.X' n).F.π R := (T.isCubeOf n).2.2.2.1 R hR
    obtain ⟨-, R₀, hR₀, hR₀le⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_and_exists_liesOver_of_mem_cube hcube
    refine Fin.lastCases ?_ (fun l' => ?_) l
    · rw [T.v_last, boundaryMonoid, Set.mem_setOf_eq, hpi]
      have hμ0 : T.μ n ≠ 0 := fun h => (T.isCubeOf n).1 (h ▸ isAlgebraic_zero)
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_boundaryMonoid_pullToExtension_of_mem_cube hμ0 hcube
    · rw [T.v_cast]
      have ih := variable_mem_boundaryMonoid n l'
      have hmem : algebraMap (T.Kf n) (T.Kf (n+1)) ((T.X' n).v l') ∈ R := hR₀le _ (ih R₀ hR₀).1
      refine ⟨hmem, (map_ne_zero _).2 (ih R₀ hR₀).2.1, ?_⟩
      rw [hpi]
      refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.spanIn_subset_radicalIn hmem ?_
      rintro x ⟨f, ⟨R₁, hR₁, hd, hf⟩, rfl⟩
      obtain ⟨hfR₁, m, hm⟩ := (ih R₁ hR₁).2.2 hf
      obtain ⟨r, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.1 hm
      refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_comapBase.1 (hd.1 hfR₁), m, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.2 ⟨⟨_, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_comapBase.1 (hd.1 r.2)⟩, ?_⟩⟩
      simp only
      rw [← map_mul, hr, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.cubeTower_monomialCondition (i : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeVariablePowersAreMonomials T i := by
  intro R'' hR'' R _ hdom e
  have hv := variable_mem_boundaryMonoid T (i+1)
  have hprodR : ∀ s : Finset (Fin (i+1)), ∏ l ∈ s, (T.X' (i+1)).v l ^ e l ∈ R := fun s =>
    Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hdom.1 (hv l R'' hR'').1) _
  refine ⟨hprodR _, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.prod_pow_ne_zero (T.X' (i+1)) e, ?_⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.spanIn_subset_radicalIn (hprodR _) ?_
  rintro f ⟨R₀, hR₀, hd, hf⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.radicalIn_subset_of_le hd.1 ?_
  have hl : ∀ l, f ∈ radicalIn R₀ {(T.X' (i+1)).v l} := fun l => (hv l R₀ hR₀).2.2 hf
  have key : ∀ s : Finset (Fin (i+1)), f ∈ radicalIn R₀ {∏ l ∈ s, (T.X' (i+1)).v l ^ e l} := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact ⟨(hl 0).1, 0, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.2 ⟨1, by simp⟩⟩
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_radicalIn_mul (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_radicalIn_pow (hl a) _) ih
  exact key _

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
