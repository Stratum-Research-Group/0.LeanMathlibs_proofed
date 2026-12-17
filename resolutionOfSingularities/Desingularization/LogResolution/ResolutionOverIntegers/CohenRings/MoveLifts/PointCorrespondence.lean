import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety

open Relation

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

structure PointCorrespondence (PV PY : Type u) where
  lies : PY → PV → Prop
  tball : PV → PV → Prop
  om : PV → PV → Prop
  omY : PY → PY → Prop
  torY : PY → PY → Prop
  fwd : ∀ z z' P P', lies z P → omY z z' → lies z' P' → ReflTransGen (fun Q Q' => tball Q Q' ∨ om Q Q') P P'
  fwd_tor : ∀ z z' P P', lies z P → torY z z' → lies z' P' → ReflTransGen (fun Q Q' => tball Q Q' ∨ om Q Q') P P'
  conv_ball : ∀ P P', tball P P' → ∃ z z', lies z P ∧ lies z' P' ∧ omY z z'
  conv_om : ∀ P P', om P P' → ∃ z z', lies z P ∧ lies z' P' ∧ ReflTransGen (fun y y' => omY y y' ∨ torY y y') z z'
  same_under : ∀ z P P', lies z P → lies z P' → tball P P'
  ex_under : ∀ z, ∃ P, lies z P
  ex_over : ∀ P, ∃ z, lies z P

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
