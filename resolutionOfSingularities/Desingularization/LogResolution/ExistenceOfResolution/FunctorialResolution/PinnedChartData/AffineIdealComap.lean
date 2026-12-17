import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ExistenceOfAdaptedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.AffineIdealComap
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.mem_affineIdeal_comap {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T)
    (I : (Spec (CommRingCat.of R)).IdealSheafData) {r : R} (hr : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I) :
    φ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (Spec.map (CommRingCat.ofHom φ))) := by
  obtain ⟨K, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf I
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal] at hr
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  exact Ideal.mem_map_of_mem φ hr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.chartSection_mem {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] (J : V.IdealSheafData)
    {r : χ.S ⧸ Ideal.span {χ.C.equation p}} (hr : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection χ r ∈ J.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ) := by
  obtain ⟨K, hK⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (J.comap χ.c)
  have e1 : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).fromSpec = _root_.Desingularization.Blowup.specIdealSheaf (K.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection χ)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartSection_spec χ, Scheme.IdealSheafData.comap_comp, hK,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
  have e2 : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)).fromSpec = _root_.Desingularization.Blowup.specIdealSheaf (J.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_fromSpec_eq_specIdealSheaf J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.chartImage χ))
  have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (e2.symm.trans e1)
  rw [hK, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal] at hr
  rw [e3]
  exact Ideal.mem_map_of_mem _ hr

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.AffineIdealComap
