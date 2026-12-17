import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.HomogeneityFromNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.isUnit_torusCoordinate {X : Scheme.{u}} (U : X.affineOpens) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.torusCoordinate U) :=
  (LaurentPolynomial.isUnit_T 1).map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.weight_restrict {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X0 V : Scheme.{u}} (q : Er.EE ⟶ X0) (ρ : V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction V) (hc : c.IsAdmissible) (hUp : c.IsWeightedOver Er q ρ) (W : V.affineOpens) (hW : W ∈ c.charts) :
    V.presheaf.map (homOfLE le_top).op (ρ.appTop Er.T') ∈ c.weight W 1 ∧
      V.presheaf.map (homOfLE le_top).op (ρ.appTop Er.w) ∈ c.weight W (-(Er.r0 : ℤ)) := by
  constructor
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_weight_of_locally_mem c hc W hW _ _ fun x hx => ?_
    obtain ⟨U', hU', U0, -, hxU', hU'le⟩ := hUp.1 x
    obtain ⟨W', hW', hxW', hW'W, hW'U'⟩ := hc.2.1 W hW U' hU' x hx hxU'
    refine ⟨W', hW', hxW', hW'W, ?_⟩
    obtain ⟨-, hT', -⟩ := hUp.2 U0 W' hW' (hW'U'.trans hU'le)
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    exact hT'
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_weight_of_locally_mem c hc W hW _ _ fun x hx => ?_
    obtain ⟨U', hU', U0, -, hxU', hU'le⟩ := hUp.1 x
    obtain ⟨W', hW', hxW', hW'W, hW'U'⟩ := hc.2.1 W hW U' hU' x hx hxU'
    refine ⟨W', hW', hxW', hW'W, ?_⟩
    obtain ⟨-, -, hw⟩ := hUp.2 U0 W' hW' (hW'U'.trans hU'le)
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    exact hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.actionMap_globalSections {V : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction V) (W : V.affineOpens) (x : Γ(V, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W).appTop x = (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(V, W.1)))).inv
      (c.coaction W (V.presheaf.map (homOfLE le_top).op x)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec W.2 (c.coaction W) x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.projectionMap_globalSections {V : Scheme.{u}} (W : V.affineOpens) (x : Γ(V, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W).appTop x = (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(V, W.1)))).inv
      (LaurentPolynomial.C (V.presheaf.map (homOfLE le_top).op x)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec W.2 LaurentPolynomial.C x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.action_coordinate {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X0 V : Scheme.{u}} (q : Er.EE ⟶ X0) (ρ : V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction V) (hc : c.IsAdmissible) (hUp : c.IsWeightedOver Er q ρ) (W : V.affineOpens) (hW : W ∈ c.charts) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W ≫ ρ).appTop Er.T' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.torusCoordinate W * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W ≫ ρ).appTop Er.T' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.torusCoordinate W ^ Er.r0 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W ≫ ρ).appTop Er.w = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W ≫ ρ).appTop Er.w := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.weight_restrict Er q ρ c hc hUp W hW
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff] at h1 h2
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.actionMap_globalSections, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.projectionMap_globalSections, h1, h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.torusCoordinate, ← map_mul,
    ← map_pow]
  constructor
  · congr 1
    rw [mul_comm]
    exact LaurentPolynomial.single_eq_C_mul_T _ _
  · congr 1
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_pow, mul_left_comm, ← LaurentPolynomial.T_add]
    simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionCoordinates
