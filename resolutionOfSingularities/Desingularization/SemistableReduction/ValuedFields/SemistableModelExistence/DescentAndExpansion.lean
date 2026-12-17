import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.InductiveReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableReductionExistence
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AffineSemistableReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TranscendentalCenter
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CenterOfFarRoots
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CenterOfCloseRoots
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootApproximation
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ConstantReduction
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.MinpolyDegreeDecrease
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CoefficientCount
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LeadingFormComputation
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ResidueRoots
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RationalRankResidueDegree
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TorsionFreeVariable
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LocalUniformizationDVR
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LocalUniformizationAdjoin
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.PotentialBound
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootCount
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FarPrimitiveElement
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SeparableJacobianCriterion
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableModelDescent
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedOfResidueField
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence
open Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction (IsAlgClosedNontrivialValued transcendental)

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem leadingCoeff_valuation (hg : IsAlgClosedNontrivialValued k Ω w) : HighestTermValue Ω w :=
  leadingForm_computation (ValuedFieldExtensions.AlgebraicallyClosedValuedField.newtonPolygon_slopes (transcendental hg))

theorem isSemistable_of_residueField (hg : IsAlgClosedNontrivialValued k Ω w) : DomainCondition k Ω w :=
  exists_monomial_center_of_transcendental (transcendental hg) (ValuationCharts.ChartConstruction.toric_adjoin hg) (ValuationCharts.ChartConstruction.refine hg)

theorem induction_on_degree (hg : IsAlgClosedNontrivialValued k Ω w) : DecreasesInvariant k Ω w :=
  exists_smaller_minpoly_degree (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le (transcendental hg))

theorem descent_semistableModel (hg : IsAlgClosedNontrivialValued k Ω w) : Descends k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ChartExpansion.descent_semistableModel (ValuationCharts.ChartConstruction.descends_separable hg) (ValuationCharts.ChartConstruction.chart_normal hg) (ValuationCharts.ChartConstruction.refine hg)

theorem isSemistable_of_baseChange (hg : IsAlgClosedNontrivialValued k Ω w) : RefinedStandardForm k Ω w :=
  rationalRank_add_trdeg_le (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le (transcendental hg))

theorem torsion_eq (hg : IsAlgClosedNontrivialValued k Ω w) : TorusCoordinates k Ω w :=
  isTorsionFree_X (transcendental hg) (ValuationCharts.ChartConstruction.perronMultiplicative hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le (transcendental hg))

theorem uniformizer_dvd (hg : IsAlgClosedNontrivialValued k Ω w) : ExpansionDescentCondition k Ω w :=
  localUniformization_of_dvr (transcendental hg) (ValuationCharts.ChartConstruction.exists_lift_chart hg) (descent_semistableModel hg) (ValuationCharts.ChartConstruction.refine hg)

theorem uniformizer_dvd_of_coeffCount (hg : IsAlgClosedNontrivialValued k Ω w) : CountDescentCondition k Ω w :=
  localUniformization_adjoin (ValuationCharts.ChartConstruction.exists_lift_chart hg) (descent_semistableModel hg) (ValuationCharts.ChartConstruction.refine hg)

theorem exists_distant_primitiveElement (hg : IsAlgClosedNontrivialValued k Ω w) : HasFarPrimitiveElement k Ω w :=
  exists_primitive_element_far_from_conjugates (transcendental hg)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem isClosed_locus (hg : IsAlgClosedNontrivialValued k Ω w) : IsHenselizationClosed k Ω w p :=
  mem_of_close_root (transcendental hg) (ValuationCharts.ChartConstruction.refine hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p (transcendental hg))
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.divisible_valueGroup p (transcendental hg))

theorem constant (hg : IsAlgClosedNontrivialValued k Ω w) : IsConstant k Ω w p :=
  constant_semistableReduction (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ringEquiv_lift (transcendental hg))
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.krasner_lemma (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.krasner_approximation p (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isAlgebraicallyClosed_residueField p (transcendental hg))

theorem expansion (hg : IsAlgClosedNontrivialValued k Ω w) : Expansion k Ω w :=
  expansion_semistableReduction (transcendental hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.hensel_simple_root p (transcendental hg))

theorem valuation_bound (hg : IsAlgClosedNontrivialValued k Ω w) : ExpansionComparison k Ω w p :=
  rootCount_le (exists_lift_of_residue (k := k) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.newtonPolygon_slopes (transcendental hg)))

theorem isSemistable_of_coeffCount (hg : IsAlgClosedNontrivialValued k Ω w) (hE : ExchangeCondition k Ω w) (hT : TaylorExpansion k Ω w) : CountCondition k Ω w p :=
  exists_center_of_roots_far (transcendental hg)
    (exists_center_of_roots_close (transcendental hg) (ValuationCharts.ChartConstruction.exists_standard_form hg) (ValuationCharts.ChartConstruction.dual hg)
      (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isAlgebraicallyClosed_of_residueField p (transcendental hg) (ValuationCharts.ChartConstruction.dual hg)) (leadingCoeff_valuation hg)
      (coeffCount_bound (leadingCoeff_valuation hg)) hE hT (isSemistable_of_baseChange hg) (uniformizer_dvd_of_coeffCount hg) (ValuationCharts.ChartConstruction.refine hg))
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p (transcendental hg)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.divisible_valueGroup p (transcendental hg))
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.exists_extension_valuation p (transcendental hg))

theorem semistableModel_exists_of_descent (hg : IsAlgClosedNontrivialValued k Ω w) (hE : ExchangeCondition k Ω w) (hT : TaylorExpansion k Ω w) (hExpansionCondition : ExpansionCondition k Ω w p)
    (hD : DescentCondition k Ω w) : LocalUniformization.SemistableModelExists k Ω w :=
  exists_semistable_reduction (exists_semistable_reduction_of_induction (isSemistable_of_residueField hg) hExpansionCondition (isSemistable_of_coeffCount p hg hE hT) (isClosed_locus p hg) (constant p hg) hD (induction_on_degree hg))
    (ValuationCharts.ChartConstruction.rank_one hg) (ValuationCharts.ChartConstruction.invariant_of_henselization p hg) affine_semistableReduction (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le (transcendental hg))
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (transcendental hg))

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence
