import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.ImagePointsOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ImagePointConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ImagePointExistence.ImagePointExists
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ImagePointExistence.image_point_exists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ExistsImageUntiltPoint.{u} p := by
  intro E N s X ρ hU O _ _ _ Vp hAC hSF χ' j' hs hj'
  have hπ : X.π = E.boundaryIdeal.comap ρ := hU.2.1
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ' X.π X.B hs j' hj'
  have hy : ρ.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base x) ∈ (E.boundaryIdeal.support : Set E.EE) := by
    rw [hπ, Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨χ₀, L, hoi, hz, -, -, -, -, hpi, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p E.EE E.s E.boundaryIdeal E.colorDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.isColoredSncScheme E) ⊤ _ trivial hy
  have := hoi
  obtain ⟨j₀, hCh₀, hI₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_image_untilt_point_on_chart Vp hAC hSF ρ E.boundaryIdeal X.π hπ X.B χ' hs j' hj' x hsp χ₀ hz hpi
  exact ⟨χ₀, j₀, hCh₀, hI₀⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ImagePointExistence.ImagePointExists
