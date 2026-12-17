import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.DescentAndExpansion
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootAdjunction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FiniteExtensionDescent
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedOfResidueField
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExchangeCondition
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ApproximateRootLift
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence
open Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction (IsAlgClosedNontrivialValued transcendental)

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem isSemistable_of_expansion (hg : IsAlgClosedNontrivialValued k Ω w) : ExpansionCondition k Ω w p :=
  exists_center_of_root_adjunction (transcendental hg) (ValuationCharts.ChartConstruction.exists_standard_form hg) (torsion_eq hg) (expansion p hg) (valuation_bound p hg)
    (count_le_potential_bound (transcendental hg)) (isSemistable_of_baseChange hg) (uniformizer_dvd hg) (ValuationCharts.ChartConstruction.refine hg)

theorem descent_finiteExtension (hg : IsAlgClosedNontrivialValued k Ω w) : DescentCondition k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ChartExpansion.descent_finiteExtension (transcendental hg) (descent_semistableModel hg) (ValuationCharts.ChartConstruction.refine hg)

theorem exchangeCondition_of_isAlgClosedNontrivialValued (hg : IsAlgClosedNontrivialValued k Ω w) : ExchangeCondition k Ω w :=
  exchangeCondition_semistableReduction (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.hensel_newton (transcendental hg)) separable_jacobian_criterion (exists_distant_primitiveElement hg)

theorem taylor_expansion (hg : IsAlgClosedNontrivialValued k Ω w) : TaylorExpansion k Ω w :=
  approximate_root_lift (transcendental hg) (leadingCoeff_valuation hg) (ValuationCharts.ChartConstruction.monotone hg)

theorem semistableModel_exists (hg : IsAlgClosedNontrivialValued k Ω w) : LocalUniformization.SemistableModelExists k Ω w :=
  semistableModel_exists_of_descent p hg (exchangeCondition_of_isAlgClosedNontrivialValued p hg) (taylor_expansion p hg) (isSemistable_of_expansion p hg) (descent_finiteExtension p hg)

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence
