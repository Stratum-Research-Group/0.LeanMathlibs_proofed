import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.StalkWeightIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.WeightIdealsExist
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_parameter_mem_weight_neg {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ X) :
    ∀ U ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).St, (Er.EE.presheaf.map (homOfLE le_top).op).hom Er.w ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q).wt U (-(Er.r0 : ℤ)) := by
  rintro U' ⟨U, hU⟩
  apply AddSubgroup.subset_closure
  refine ⟨U, hU, 1, 0, 1, by ring, ?_⟩
  simp only [map_one, pow_zero, one_mul, zpow_one, IsUnit.unit_spec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.descent_weight_ideals_exist (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentWeightIdealsExist.{u} p := by
  intro Tr hTr κ E Er q t U hflat hup hκ hr0 hexp hrun Nu ν hν φ hφ gN gY hgN hgY hN hY l
  have hNw := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_weight_of_isHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading Er q) gN hgN (ν ≫ Er.I.subschemeι) hN Er.w (-(Er.r0 : ℤ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_parameter_mem_weight_neg Er q)
  have hYw := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_weight_of_isHom gN gY hgY φ hY _ _ hNw
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_weight_ideal gY hgY Er.r0 Er.r0_pos (fun V hV => ?_) l
  have hunit : IsUnit ((U.Ifff.subscheme.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom
      ((φ.app ⊤).hom (((ν ≫ Er.I.subschemeι).app ⊤).hom Er.w))) :=
    ((Er.w_unit.map _).map _).map _
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact hYw V hV

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.WeightIdealsExist
