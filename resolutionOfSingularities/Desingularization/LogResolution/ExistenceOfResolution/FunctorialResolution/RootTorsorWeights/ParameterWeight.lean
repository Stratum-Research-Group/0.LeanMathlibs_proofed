import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.Supports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.ParameterWeight
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.parameter_mem_weight_one (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E)
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D.gN (D.ν ≫ D.Er.I.subschemeι))
    (V : D.Nu.affineOpens) (hV : V ∈ D.gN.St) (U0 : D.Er.EE.affineOpens) (hU0 : U0 ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q).St)
    (h : V.1 ≤ (D.ν ≫ D.Er.I.subschemeι) ⁻¹ᵁ U0.1) :
    D.Nu.presheaf.map (homOfLE le_top : V.1 ⟶ ⊤).op ((D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T') ∈ D.gN.wt V 1 := by
  have hU0' := hU0
  obtain ⟨U, hU⟩ := hU0'
  have hs : D.Er.EE.presheaf.map (homOfLE le_top : U0.1 ⟶ ⊤).op D.Er.T' ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q).wt U0 1 := by
    apply AddSubgroup.subset_closure
    refine ⟨U, hU, 1, 1, 0, by simp, ?_⟩
    simp
  have key := hH.2 U0 hU0 V hV h 1 _ hs
  convert key using 1
  have e := congrArg (fun g => g.hom D.Er.T')
    (Scheme.Hom.map_appLE (D.ν ≫ D.Er.I.subschemeι) h (homOfLE le_top : U0.1 ⟶ ⊤).op)
  simp only [CommRingCat.comp_apply] at e
  rw [Scheme.Hom.appLE] at e
  simp only [CommRingCat.comp_apply] at e
  rw [e]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.ParameterWeight
