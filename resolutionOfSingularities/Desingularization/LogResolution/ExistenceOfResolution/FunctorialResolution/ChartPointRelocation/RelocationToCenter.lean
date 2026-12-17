import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm {V : Scheme.{u}} (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₁ j₂ j₁ := by
  obtain ⟨h, hE⟩ := h
  refine ⟨h.symm, ?_⟩
  rw [← hE, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (Ideal.quotEquivOfEq h.symm).toRingHom.comp (Ideal.quotEquivOfEq h).toRingHom
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.relocate_untilt_point_to_center (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.UntiltPointsRelocate.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ L γ hst j hj
  have hs : χ.IsStrict X.π X.B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hst
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B hs j hj
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x, hx, fun χ' hs' hoi hz => ?_⟩
  have := hoi
  obtain ⟨j', hCh', hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF X.π X.B χ hs j hj x hsp χ' hz hs'.1
  exact ⟨j', hCh', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ' χ j' j hSame⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
