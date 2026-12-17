import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.LocalMonomialization
import Desingularization.LogResolution.ValuationCharts.NearnessBounds
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem perronPositiveBasis : PerronPositiveBasis := Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis

theorem existsPositiveLatticeBasis : ExistsPositiveLatticeBasis := existsPositiveLatticeBasis_of_perronPositiveBasis perronPositiveBasis

omit [IsAlgClosed Ω] in
theorem existsMonomialBasis : ExistsMonomialBasis Ω w := existsMonomialBasis_of_existsPositiveLatticeBasis existsPositiveLatticeBasis

theorem chartParamsSpanAndTrdeg_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartParamsSpanAndTrdeg k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP p hk

theorem coordIdealsPrime_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : CoordIdealsPrime k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.coordIdealIsPrime_of_charP p hk

theorem chartMonomialProperties_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartMonomialProperties k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.monomialProperties_of_charP p hk

theorem chartGOfDenOver_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ValuationChartDenominatorsOver k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk

theorem toricRefinement_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ToricRefinement k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro K C Ψ hΨ
  obtain ⟨C', h1, h2, -, h3⟩ := LocalUniformizationCharts.existsToricRefinement_of_charP (w := w) p hk K C Ψ hΨ
  exact ⟨C', h1, h2, h3⟩

theorem localMonomializationOneModelDirected_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : LocalMonomializationOneModelDirected k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
