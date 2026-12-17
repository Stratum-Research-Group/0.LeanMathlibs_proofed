import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.Charts.PerronTransformation
import Desingularization.SemistableReduction.ValuedFields.Charts.PerronKernel
import Desingularization.SemistableReduction.ValuedFields.Charts.PrestandardChart
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChart
import Desingularization.SemistableReduction.ValuedFields.Charts.MonomialMembership
import Desingularization.SemistableReduction.ValuedFields.Charts.SeparableChart
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartExistence
import Desingularization.SemistableReduction.ValuedFields.Charts.SameResidueExtension
import Desingularization.SemistableReduction.ValuedFields.Charts.ToricRefinement
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueDichotomy
import Desingularization.SemistableReduction.ValuedFields.Charts.AlgebraicExtension
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueReduction
import Desingularization.SemistableReduction.ValuedFields.Charts.AdjoinChart
import Desingularization.SemistableReduction.ValuedFields.Charts.ToricAdjoinChart
import Desingularization.SemistableReduction.ValuedFields.Charts.RankOneCharts
import Desingularization.SemistableReduction.ValuedFields.Charts.MinimalDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.Descent
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.NewtonApproximation
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueFieldExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.Charts.RefinedChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

abbrev IsAlgClosedNontrivialValued (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

omit [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] in
theorem transcendental (hg : IsAlgClosedNontrivialValued k Ω w) : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hg

theorem exists_perronTransform : perronTransform := exists_perron_transform

theorem perronKernel : PerronKernel := exists_perron_transform_kernel exists_perronTransform

theorem perronMultiplicative (hg : IsAlgClosedNontrivialValued k Ω w) : PerronMultiplicative k Ω w := exists_chart_mul perronKernel (transcendental hg)

theorem prestandard_form (hg : IsAlgClosedNontrivialValued k Ω w) : IsPrestandardChart k Ω w := exists_standardChart_of_residue_separable (transcendental hg)

theorem exists_standard_form (hg : IsAlgClosedNontrivialValued k Ω w) : IsStandardChart k Ω w := exists_standardChart_of_separable (transcendental hg) (prestandard_form hg)

theorem standard_form (hg : IsAlgClosedNontrivialValued k Ω w) : StandardForm k Ω w := exists_standardChart (transcendental hg) (prestandard_form hg)

theorem monotone (hg : IsAlgClosedNontrivialValued k Ω w) : IsMonomialValuation k Ω w := monomial_mem_chart (transcendental hg)

theorem separable (hg : IsAlgClosedNontrivialValued k Ω w) : HasSeparatingCoordinate k Ω w := exists_separable_chart hg

theorem exists_chart (hg : IsAlgClosedNontrivialValued k Ω w) : ExistsEtaleSemistableChart k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuationCharts.exists_chart (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le (transcendental hg)) (separable hg)

theorem extension_same : IsImmediateExtension k Ω w := Desingularization.SemistableReduction.RegularModels.ValuationCharts.extension_same

theorem exists_toric (hg : IsAlgClosedNontrivialValued k Ω w) : IsToricChart k Ω w := exists_toricChart_of_value_group hg

theorem isToric (hg : IsAlgClosedNontrivialValued k Ω w) : IsToric k Ω w := ToricRefinement.toricGroup hg

theorem residue_dichotomy : ResidueFieldDichotomy k Ω w := Desingularization.SemistableReduction.RegularModels.ValuationCharts.residue_dichotomy

theorem algebraic_extension (hg : IsAlgClosedNontrivialValued k Ω w) : IsAlgebraicValuationExtension k Ω w := Desingularization.SemistableReduction.RegularModels.ValuationCharts.algebraic_extension (exists_chart hg)

theorem toric_adjoin (hg : IsAlgClosedNontrivialValued k Ω w) : ToricAdjacentChart k Ω w :=
  exists_toric_adjoin_chart (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le (transcendental hg)) residue_dichotomy (algebraic_extension hg) (perronMultiplicative hg)

theorem rank_one (hg : IsAlgClosedNontrivialValued k Ω w) : LocalUniformizationOfDimensionOne k Ω w := exists_chart_of_rank_one (transcendental hg) (exists_toric hg)

theorem descends_minimal (hg : IsAlgClosedNontrivialValued k Ω w) : DescentToMinimalChart k Ω w := Desingularization.SemistableReduction.RegularModels.ValuationCharts.descends_minimal (monotone hg)

theorem refine (hg : IsAlgClosedNontrivialValued k Ω w) : ChartExpansion.IsRefinement k Ω w :=
  exists_refined_chart (transcendental hg) (exists_toric hg) (monotone hg)

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction
