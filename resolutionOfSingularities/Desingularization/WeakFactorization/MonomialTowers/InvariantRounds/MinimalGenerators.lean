import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.OpenRhoLocus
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S1 S2 : Set K} (h : S1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R S2) :
    _root_.Desingularization.LogRegularModels.spanIn R S1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R S2 :=
  SetLike.coe_subset_coe.2 (Submodule.span_le.2 h)

theorem mem_spanIn_finite_witness {R : Subalgebra k K} {S2 : Set K} {x : K} (h : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S2) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' → x ∈ _root_.Desingularization.LogRegularModels.spanIn R'' S2 := by
  obtain ⟨n, f, t, hft⟩ := Submodule.mem_span_set'.1 h
  refine ⟨Set.range (fun i => (f i : K)), Set.finite_range _, ?_, fun R'' hT => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (f i).2
  · show x ∈ (Submodule.span R'' S2 : Set K)
    rw [← hft]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hfi : ((f i : K)) ∈ R'' := hT ⟨i, rfl⟩
    have e : f i • ((t i : K)) = (⟨(f i : K), hfi⟩ : R'') • ((t i : K)) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (t i).2)

theorem subset_spanIn_finite_witness {R : Subalgebra k K} {S1 S2 : Set K} (h1 : S1.Finite) (h : S1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R S2) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' → S1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R'' S2 := by
  classical
  obtain ⟨F, rfl⟩ := h1.exists_finset_coe
  clear h1
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun _ _ x hx => by simp at hx⟩
  | insert a F ha ih =>
    obtain ⟨T1, h1f, h1R, h1⟩ := ih (fun x hx => h (by rw [Finset.coe_insert]; exact Or.inr hx))
    obtain ⟨T2, h2f, h2R, h2⟩ := mem_spanIn_finite_witness (h (by rw [Finset.coe_insert]; exact Or.inl rfl))
    refine ⟨T1 ∪ T2, h1f.union h2f, Set.union_subset h1R h2R, fun R'' hT x hx => ?_⟩
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · exact h2 R'' (fun y hy => hT (Or.inr hy))
    · exact h1 R'' (fun y hy => hT (Or.inl hy)) hx

theorem spanIn_eq_finite_witness {R : Subalgebra k K} {S1 S2 : Set K} (h1 : S1.Finite) (h2 : S2.Finite)
    (h : _root_.Desingularization.LogRegularModels.spanIn R S1 = _root_.Desingularization.LogRegularModels.spanIn R S2) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' → _root_.Desingularization.LogRegularModels.spanIn R'' S1 = _root_.Desingularization.LogRegularModels.spanIn R'' S2 := by
  obtain ⟨T1, f1, r1, w1⟩ := subset_spanIn_finite_witness h1 (fun x hx => by
    have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S1 := Submodule.subset_span hx
    rwa [h] at hx')
  obtain ⟨T2, f2, r2, w2⟩ := subset_spanIn_finite_witness h2 (fun x hx => by
    have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S2 := Submodule.subset_span hx
    rwa [← h] at hx')
  refine ⟨T1 ∪ T2, f1.union f2, Set.union_subset r1 r2, fun R'' hT => Set.Subset.antisymm ?_ ?_⟩
  · exact spanIn_subset_of_subset (w1 R'' fun y hy => hT (Or.inl hy))
  · exact spanIn_subset_of_subset (w2 R'' fun y hy => hT (Or.inr hy))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dickson_minimal_finite {r : ℕ} (N : Set (Fin r → ℕ)) :
    {a | Minimal (· ∈ N) a}.Finite ∧ ∀ a ∈ N, ∃ b, Minimal (· ∈ N) b ∧ b ≤ a := by
  refine ⟨WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _), fun a ha => ?_⟩
  obtain ⟨b, hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ N) a ha
  exact ⟨b, hmin, hle⟩

theorem monomial_split_sub {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) {a b : Fin C.r → ℕ} (h : b ≤ a) :
    monomial C a = monomial C (a - b) * monomial C b := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Pi.sub_apply, Nat.sub_add_cancel (h i)]

theorem monomial_mem_of_exponents_mem {R R'' : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (he : ∀ i, ((C.e i : Kˣ) : K) ∈ R'')
    (a : Fin C.r → ℕ) : monomial C a ∈ R'' := by
  unfold monomial
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (he i) _

def presentationGenerators {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set K :=
  monomial P.coordinates '' P.initialSize ∪ ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j

def minimalGenerators {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set K :=
  monomial P.coordinates '' {a | Minimal (· ∈ P.initialSize) a} ∪ ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' {a | Minimal (· ∈ P.size j) a}

theorem minimalGenerators_finite {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : (minimalGenerators P).Finite :=
  ((dickson_minimal_finite P.initialSize).1.image _).union (Set.finite_iUnion fun j => (dickson_minimal_finite (P.size j)).1.image _)

theorem minimalGenerators_subset {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : minimalGenerators P ⊆ presentationGenerators P := by
  rintro x (⟨a, ha, rfl⟩ | hx)
  · exact Or.inl ⟨a, ha.prop, rfl⟩
  · rw [Set.mem_iUnion] at hx
    obtain ⟨j, a, ha, rfl⟩ := hx
    exact Or.inr (Set.mem_iUnion.2 ⟨j, a, ha.prop, rfl⟩)

theorem spanIn_presentationGenerators {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R)
    (he : ∀ i, ((P.coordinates.e i : Kˣ) : K) ∈ R'') : _root_.Desingularization.LogRegularModels.spanIn R'' (presentationGenerators P) = _root_.Desingularization.LogRegularModels.spanIn R'' (minimalGenerators P) := by
  refine Set.Subset.antisymm (spanIn_subset_of_subset ?_) (spanIn_subset_of_subset fun x hx => Submodule.subset_span (minimalGenerators_subset P hx))
  have hsm : ∀ (c : K) (x : K), c ∈ R'' → x ∈ minimalGenerators P → c * x ∈ _root_.Desingularization.LogRegularModels.spanIn R'' (minimalGenerators P) := by
    intro c x hc hx
    have e : c * x = (⟨c, hc⟩ : R'') • x := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  rintro x (⟨a, ha, rfl⟩ | hx)
  · obtain ⟨b, hb, hba⟩ := (dickson_minimal_finite P.initialSize).2 a ha
    rw [monomial_split_sub P.coordinates hba]
    exact hsm _ _ (monomial_mem_of_exponents_mem P.coordinates he _) (Or.inl ⟨b, hb, rfl⟩)
  · rw [Set.mem_iUnion] at hx
    obtain ⟨j, a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hba⟩ := (dickson_minimal_finite (P.size j)).2 a ha
    show monomial P.coordinates a * P.coordinates.y (P.unit j) ∈ _
    rw [monomial_split_sub P.coordinates hba, mul_assoc]
    exact hsm _ _ (monomial_mem_of_exponents_mem P.coordinates he _) (Or.inr (Set.mem_iUnion.2 ⟨j, b, hb, rfl⟩))

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
