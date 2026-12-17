import Desingularization.Functorial.BlowupTower.VarietiesAndBlowupTowers
import Desingularization.FunctorialResolution.FunctorialResolutionFromCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionOverPerfectFields
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.toFunctorialVariety {k : Type u} [Field k] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) : _root_.Desingularization.Functorial.Variety k :=
  ⟨V.X, V.s, V.reduced, V.separated, V.lft, V.qc⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ofFunctorialBlowupTower {X : Scheme.{u}} (T : _root_.Desingularization.Functorial.BlowupTower X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X :=
  ⟨T.stage, T.toBase, T.blowupMap, T.center, T.isIso_toBase_zero, T.blowupMap_comp_toBase, T.isBlowup⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.functorialResolutionPerfectField_of_hasFunctorialResolution (h : _root_.Desingularization.Functorial.HasFunctorialResolution.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionPerfectField.{u} := by
  intro k _ _ p _ _
  obtain ⟨T, h1, h2⟩ := h k p
  exact ⟨fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ofFunctorialBlowupTower (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.toFunctorialVariety V)), fun V => h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.toFunctorialVariety V),
    fun V V' f hf hs => h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.toFunctorialVariety V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.toFunctorialVariety V') f hf hs⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.has_functorial_resolution_charP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HasFunctorialResolutionCharP.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.functorialResolutionPerfectField_of_hasFunctorialResolution _root_.Desingularization.FunctorialResolution.functorial_resolution.{u}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionOverPerfectFields
