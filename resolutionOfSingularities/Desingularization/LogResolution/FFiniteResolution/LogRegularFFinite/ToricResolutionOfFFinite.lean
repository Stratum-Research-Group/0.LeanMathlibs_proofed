import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.OneBlowupResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

def RelativeEquivalenceOfThickLocalUniformization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [Desingularization.LogResolution.FFiniteCharPos k], (∀ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) →
    ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n

def ToricResolutionOfFFinite : Prop := ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution.{u} k

def ExistsRegularSncBlowupOfToricResolution : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], (∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.ToricResolution.{u} k →
    ExistsRegularSncBlowup.{u} k

theorem oneBlowupResolution_of_toricResolution (p : ℕ) [Fact p.Prime] (h2 : RelativeEquivalenceOfThickLocalUniformization.{u} p) (hT : ToricResolutionOfFFinite.{u}) (h1 : ExistsRegularSncBlowupOfToricResolution.{u}) :
    OneBlowupResolutionOfThickLocalUniformization.{u} p := by
  intro k _ _ hk hE
  haveI : Desingularization.LogResolution.FFiniteCharPos k := Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite.fFiniteCharPos_of_isFFinite k p hk
  exact h1 k (h2 k hE) (hT k)

theorem reducedSncResolutionByOneBlowup_of_toricResolution (h1 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p)
    (h2 : ∀ (p : ℕ) [Fact p.Prime], RelativeEquivalenceOfThickLocalUniformization.{u} p) (hT : ToricResolutionOfFFinite.{u}) (hO : ExistsRegularSncBlowupOfToricResolution.{u}) :
    Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution.ReducedSncResolutionByOneBlowupOverFFiniteField.{u} :=
  reducedSncResolutionByOneBlowup_of_oneBlowupResolution h1 fun p _ => oneBlowupResolution_of_toricResolution p (h2 p) hT hO

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
