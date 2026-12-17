import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.toAmbient {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) {W : Scheme.{u}}
    (πs : W ⟶ D.U.Ifff.subscheme) : W ⟶ E.EE :=
  πs ≫ D.φ ≫ D.ν ≫ D.Er.I.subschemeι ≫ D.q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.LiftThroughFiniteBirational : Prop :=
  ∀ (B F W : Scheme.{u}) (ν : F ⟶ B) (U : B.Opens) (h : W ⟶ B), IsFinite ν → IsIso (ν ∣_ U) →
    IsLocallyNoetherian W → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W → Dense ((h ⁻¹ᵁ U : W.Opens) : Set W) → ∃ g : W ⟶ F, g ≫ ν = h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
