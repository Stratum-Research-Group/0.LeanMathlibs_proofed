import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.FiniteWitnesses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def RhoGeLocusOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II → IsLogMonomial π II X → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) →
  ∀ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A → _root_.Desingularization.LogRegularModels.spec A ⊆ X → ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, II R ≠ monomialHull π II R → OrderAtLeast π II R n →
  ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A, _root_.Desingularization.LogRegularModels.IsUnitIn R'' f → II R'' ≠ monomialHull π II R'' → OrderAtLeast π II R'' n

variable {k}

theorem locus_closed_of_rhoGe_locus_open (hRO : RhoGeLocusOpen k) : LocusClosed k := by
  intro K _ _ X π II ρ₀ hIn A hA hAX
  obtain ⟨⟨hX, hI, hL, hM, -⟩, -, -⟩ := hIn
  refine ⟨{f | f ∈ A ∧ ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A,
      _root_.Desingularization.LogRegularModels.IsUnitIn R'' f → ¬ InNonMonomialLocus π II ρ₀ R''},
    fun f hf => hf.1, fun R hR => ⟨fun hZ f hf => ?_, fun hS => ?_⟩⟩
  · refine ⟨le_of_mem_spec hR hf.1, fun hu => hf.2 R hR hu hZ⟩
  · by_contra hZ
    have key : ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧
        ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A,
          _root_.Desingularization.LogRegularModels.IsUnitIn R'' f → ¬ InNonMonomialLocus π II ρ₀ R'' := by
      by_cases he : II R = monomialHull π II R
      · obtain ⟨f, hfA, hfR, hf⟩ := exists_unit_eq_monomialHull_nhd hX hI hL hM hA hAX hR he
        exact ⟨f, hfA, hfR, fun R'' hR'' hu hZ'' => hZ''.1 (hf R'' hR'' hu)⟩
      · have hO : OrderAtLeast π II R (ρ₀ + 1) := by
          by_contra hO
          exact hZ ⟨he, hO⟩
        obtain ⟨f, hfA, hfR, hf⟩ := hRO K X π II (ρ₀ + 1) hX hI hL hM A hA hAX R hR he hO
        exact ⟨f, hfA, hfR, fun R'' hR'' hu hZ'' => hZ''.2 (hf R'' hR'' hu hZ''.1)⟩
    obtain ⟨f, hfA, hfR, hf⟩ := key
    exact (hS ⟨hfA, hf⟩).2 hfR

theorem round_invariant_of_rhoGe_locus_open (hRO : RhoGeLocusOpen k) : ResidualMeasureFinite k := by
  exact round_invariant_of_locus_closed k (locus_closed_of_rhoGe_locus_open hRO)

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
