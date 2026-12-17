import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasUnitDenominator (U R' : Subalgebra k K) (x : K) : Prop := ∃ s ∈ U, _root_.Desingularization.LogRegularModels.IsUnitIn R' s ∧ s * x ∈ U

private theorem isUnitIn_mul_aux {R : Subalgebra k K} {a b : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

private theorem isUnitIn_one_aux (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem hasUnitDenominator_adjoin {U R' : Subalgebra k K} {G : Set K} (hG : ∀ g ∈ G, HasUnitDenominator U R' g) {x : K}
    (hx : x ∈ Algebra.adjoin k G) : HasUnitDenominator U R' x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hG x h
  | algebraMap r =>
    exact ⟨1, U.one_mem, isUnitIn_one_aux R', by rw [one_mul]; exact U.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hsU, hsu, hsx⟩ := hx
    obtain ⟨t, htU, htu, hty⟩ := hy
    refine ⟨s * t, U.mul_mem hsU htU, isUnitIn_mul_aux hsu htu, ?_⟩
    have : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
    rw [this]
    exact U.add_mem (U.mul_mem htU hsx) (U.mul_mem hsU hty)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hsU, hsu, hsx⟩ := hx
    obtain ⟨t, htU, htu, hty⟩ := hy
    refine ⟨s * t, U.mul_mem hsU htU, isUnitIn_mul_aux hsu htu, ?_⟩
    have : s * t * (x * y) = (s * x) * (t * y) := by ring
    rw [this]
    exact U.mul_mem hsx hty

theorem mem_spec_of_hasUnitDenominator (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {U T R' : Subalgebra k K} (hUT : U ≤ T) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec T)
    (hd : ∀ x ∈ T, HasUnitDenominator U R' x) : R' ∈ _root_.Desingularization.LogRegularModels.spec U := by
  rw [hB.spec_iff] at hR' ⊢
  obtain ⟨hloc, hTR, hT⟩ := hR'
  refine ⟨hloc, le_trans hUT hTR, ?_⟩
  intro x hx
  obtain ⟨a, haT, b, hbT, hbu, rfl⟩ := hT x hx
  obtain ⟨s, hsU, hsu, hsa⟩ := hd a haT
  obtain ⟨t, htU, htu, htb⟩ := hd b hbT
  have hs0 : s ≠ 0 := by unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hsu; exact hsu.2.1
  have ht0 : t ≠ 0 := by unfold _root_.Desingularization.LogRegularModels.IsUnitIn at htu; exact htu.2.1
  have hb0 : b ≠ 0 := by unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hbu; exact hbu.2.1
  refine ⟨(s * a) * t, U.mul_mem hsa htU, s * (t * b), U.mul_mem hsU htb,
    isUnitIn_mul_aux hsu (isUnitIn_mul_aux htu hbu), ?_⟩
  field_simp

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomials_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.monomials π R = _root_.Desingularization.LogRegularModels.monomials π' R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem isComponent_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π' ξ := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint
    _root_.Desingularization.LogRegularModels.IsLogRegular
  rw [monomials_congr h, h]

theorem order_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (h : π ξ = π' ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π' ξ := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  rw [monomials_congr h]

theorem snc_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
  rw [h]

end

end Desingularization.WeakFactorization.ToricRealization
