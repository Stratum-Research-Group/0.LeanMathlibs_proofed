import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RegularSncBlowupOfToricResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.ToricResolution
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem toricResolutionOfFFinite : ToricResolutionOfFFinite.{u} := fun k _ _ => Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.toricResolution k

def ValuationChartsOverFFiniteOfThickUniformization (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) → ∀ (k : Type u) [Field k] [CharP k p] [Desingularization.LogResolution.FFiniteCharPos k], ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartsAlongAxesAfterGaussExtension k n

def ToricRefinementAtValuationsOverFFinite : Prop := ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement k

def FramesReturnOverFFiniteGround : Prop := ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k

theorem relativeEquivalence_of_valuationChartsOverFFinite (p : ℕ) [Fact p.Prime] (hValuationChartsOverFFinite : ValuationChartsOverFFiniteOfThickUniformization.{u} p) (hT : ToricRefinementAtValuationsOverFFinite.{u}) (hR : FramesReturnOverFFiniteGround.{u}) :
    RelativeEquivalenceOfThickLocalUniformization.{u} p := fun k _ _ _ hE n => Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.hasRelativeResolutionOfEffectiveDimLE_of_toricRefinement k n (hValuationChartsOverFFinite hE k n) (hT k) (hR k)

theorem reducedSncResolutionOverFFinite_of_toricRefinement (h1 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p)
    (hValuationChartsOverFFinite : ∀ (p : ℕ) [Fact p.Prime], ValuationChartsOverFFiniteOfThickUniformization.{u} p) (hT : ToricRefinementAtValuationsOverFFinite.{u}) (hR : FramesReturnOverFFiniteGround.{u}) :
    Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution.ReducedSncResolutionByOneBlowupOverFFiniteField.{u} :=
  reducedSncResolutionByOneBlowup_of_toricResolution h1 (fun p _ => relativeEquivalence_of_valuationChartsOverFFinite p (hValuationChartsOverFFinite p) hT hR) toricResolutionOfFFinite exists_regularSncBlowup_of_toricResolution

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
