import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.EquationNonzero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.RegularChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FromFractionFieldMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.deformationRegularity_of_fractionFieldMap_of_pointwiseFractions {p : ℕ} [Fact p.Prime] (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.DeformationFractionFieldMapExists.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.DeformationPointwiseFractions.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalLiftRegular.{u} p := by
  intro sB Bs s X ρ hO hM hE χ L γ hχ hχo χB LB γB hχB hχBo B hf hZ S₁ _ G₀
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hχ.2.1
  have : IsOpenImmersion χ.c := hχo
  obtain ⟨g₀, hg, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_away_domain G₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.equation_ne_zero_in_localization χ.C hZ)
    (fun u _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isRegularLocalRing_chart_localization X χ u)
  have := hdom
  obtain ⟨T, hT1, hT2⟩ := hF sB Bs s X ρ hO χ L γ hχ hχo χB LB γB hχB hχBo B hf hZ S₁ G₀ g₀ hg
  obtain ⟨h3, h4⟩ := hP sB Bs s X ρ hO hM hE χ L γ hχ hχo χB LB γB hχB hχBo B hf hZ S₁ G₀ g₀ hg T hT1 hT2
  exact ⟨g₀, hg, hdom, T, hT1, hT2, h3, h4⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FromFractionFieldMap
