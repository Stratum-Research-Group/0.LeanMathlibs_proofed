import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.SmoothPullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionTorsors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.unit_action_torsor_of {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.RootedSetupPullbackAlongSmooth.{u} p) (hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionSpaceExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionTorsorExists.{u} p := by
  intro E Er q t hup
  obtain ⟨Y, act, pr, v, hsm, hsep, hqc, hsma, hv, hq, hT, hw, hU⟩ := hY E Er q t hup
  obtain ⟨Er1, e, hT1, hw1, hr1, hc1, hI1⟩ := hS Er Y pr hsm hsep hqc
  have hIq : Er.I = E.I.comap q := hup.1.2.2.2.1
  have hIa : Er1.I = Er.I.comap (e.hom ≫ act) := by
    rw [hI1, hIq, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      Category.assoc, hq]
  refine ⟨Er1, e.hom ≫ act, e.hom ≫ pr, ⟨inferInstance, ⟨e.hom.appTop v, hv.map _, ?_⟩, ⟨1, isUnit_one, ?_⟩, hIa⟩,
    ⟨inferInstance, ⟨1, isUnit_one, ?_⟩, ⟨1, isUnit_one, ?_⟩, hI1⟩, hr1, hc1, ?_⟩
  · rw [hT1]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hT, map_mul]
  · rw [hT1, hw1, one_mul, hr1]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul, map_pow, hT, ← hw]
    ring
  · rw [hT1, one_mul]
  · rw [hT1, hw1, one_mul, hr1]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul, map_pow]
  · intro Z f g v' hv' hfq hfT hfw
    obtain ⟨ρ', h1, h2⟩ := hU Z f g v' hv' hfq hfT hfw
    exact ⟨ρ' ≫ e.inv, by simp [h1], by simp [h2]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionTorsors
