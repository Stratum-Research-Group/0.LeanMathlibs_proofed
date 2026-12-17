import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterConditions
import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.HullsOfMonomials
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.BoundaryCasts
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialMembership
import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.ExponentBounds
import Desingularization.WeakFactorization.MonomialTowers.UnitTimesMonomial
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.LeastExponents
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn_of_generators {R : Subalgebra k K} {S T U : Set K} {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.spanIn R S)
    (hb : b ∈ _root_.Desingularization.LogRegularModels.spanIn R T) (h : ∀ s ∈ S, ∀ t ∈ T, s * t ∈ _root_.Desingularization.LogRegularModels.spanIn R U) : a * b ∈ _root_.Desingularization.LogRegularModels.spanIn R U := by
  have hab : a * b ∈ Submodule.span R S * Submodule.span R T := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at hab
  refine (Submodule.span_le.2 ?_) hab
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact h s hs t ht

theorem idealMul_subset_spanIn {I₁ J₁ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {S T U : Set K} (hI : I₁ R = _root_.Desingularization.LogRegularModels.spanIn R S)
    (hJ : J₁ R = _root_.Desingularization.LogRegularModels.spanIn R T) (h : ∀ s ∈ S, ∀ t ∈ T, s * t ∈ _root_.Desingularization.LogRegularModels.spanIn R U) : Desingularization.SemistableReduction.BallPresentations.mulIdeal I₁ J₁ R ⊆ _root_.Desingularization.LogRegularModels.spanIn R U := by
  refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [hI] at ha
  rw [hJ] at hb
  exact mul_mem_spanIn_of_generators ha hb h

theorem monomial_mul_mem_spanIn_of_le {R R' : Subalgebra k K} (hRR : R ≤ R') {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C)
    {a a' : Fin C.r → ℕ} (h : a ≤ a') {v v' : K} (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R' v) (hv' : v' ∈ R') :
    monomial C a' * v' ∈ _root_.Desingularization.LogRegularModels.spanIn R' {monomial C a * v} := by
  refine Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.2 ⟨monomial C (a' - a) * v' * v⁻¹,
    mul_mem (mul_mem (hRR (monomial_mem C hC _)) hv') hv.2.2, ?_⟩
  rw [monomial_split C h]
  field_simp [hv.2.1]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R' : Subalgebra k K} {πR : Set K}
  (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR)

noncomputable def exponentOf (x : K) : Fin Cd'.r → ℕ := by
  classical exact if h : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' x then Classical.choose h else 0

theorem exponentOf_spec {x : K} (h : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' x) : ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ x = w * monomial Cd' (exponentOf Cd' x) := by
  classical
  unfold exponentOf
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem monomial_exponentOf {x : K} (h : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' x) : ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ monomial Cd' (exponentOf Cd' x) = w * x := by
  obtain ⟨w, hw, e⟩ := exponentOf_spec Cd' h
  refine ⟨w⁻¹, isUnitIn_inv hw, ?_⟩
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hw.2.1]
  exact e

theorem exponentOf_le (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R') (hC : SncCoordinates Cd') {x x' : K}
    (hx : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' x) (hx' : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' x') (h : x' ∈ _root_.Desingularization.LogRegularModels.spanIn R' {x}) : exponentOf Cd' x ≤ exponentOf Cd' x' := by
  obtain ⟨w, hw, e1⟩ := exponentOf_spec Cd' hx
  obtain ⟨w', hw', e2⟩ := monomial_exponentOf Cd' hx'
  obtain ⟨a, ha, hax⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.1 h
  refine exponent_le_of_monomial_mem_spanIn hB hS Cd' hE hC (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.2 ⟨w' * a * w, ?_, ?_⟩)
  · exact mul_mem (mul_mem hw'.1 ha) hw.1
  · rw [e2, hax]
    conv_lhs => rw [e1]
    ring

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem mem_monomials_of_monomialUpToUnit {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) {x : K} (hx : _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial C x) : x ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  obtain ⟨b, w, hw, rfl⟩ := hx
  have hπ : π R ⊆ R := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).at_pt (TowerComposition.isOpenSubspace_self hX.is_variety) hX.is_ideal hR).1
  exact TowerComposition.mul_mem_monomials (TowerComposition.mem_monomials_of_isUnitIn hπ hw) (TowerComposition.logMonomial_mem_monomials hX hR C hC b)

theorem card_active_eq {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) :
    Nat.card (hullIndices P) = Fintype.card {j : Fin P.coefficient' // _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R} := by
  classical
  show Nat.card {j : Fin P.coefficient' // _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R} = _
  exact Nat.card_eq_fintype_card

theorem exists_minimal_monomial_generator (hMH : MonomialHullEq k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R : Subalgebra k K}
    (hR : R ∈ X) (P : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) :
    ∃ μ, monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ} ∧ (∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) ∧
      μ ∈ P.initialSize ∪ ⋃ j, P.size j := by
  obtain ⟨μ, hμ, hle⟩ := monomialHull_eq_monomial (MonomialIdealPairs.birational_algebra_facts k) hMH hS hR P hM
  refine ⟨μ, hμ, hle, ?_⟩
  have h1 : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j)) := by
    rw [← hMH K X π II R P hS hR, hμ]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem rfl
  obtain ⟨b, hb, hbμ⟩ := Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials (Desingularization.WeakFactorization.Principalization.IntrinsicExponents.isPoint_of_mem_snc_model hS hR).1 P.coordinates P.snc _ μ h1
  rwa [le_antisymm hbμ (hle b hb)] at hb

theorem mem_active_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ} (hμ : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ})
    (hle : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) (j : Fin P.coefficient') : j ∈ hullIndices P ↔ μ ∈ P.size j := by
  have hnj : ∀ b ∈ P.size j, μ ≤ b := fun b hb => hle b (Or.inr (Set.mem_iUnion.2 ⟨j, hb⟩))
  constructor
  · intro hj
    have h1 : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) := by
      have : _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R := hj
      rw [this, hμ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem rfl
    obtain ⟨b, hb, hbμ⟩ := Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials (Desingularization.WeakFactorization.Principalization.IntrinsicExponents.isPoint_of_mem_snc_model hS hR).1 P.coordinates P.snc _ μ h1
    rwa [le_antisymm hbμ (hnj b hb)] at hb
  · intro hj
    show _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R
    rw [hμ]
    apply Set.Subset.antisymm
    · refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset ?_
      rintro _ ⟨a, ha, rfl⟩
      refine Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_singleton_iff.2 ⟨monomial P.coordinates (a - μ), monomial_mem P.coordinates P.snc _, ?_⟩
      rw [monomial_split P.coordinates (hnj a ha), mul_comm]
    · refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset ?_
      rintro _ rfl
      exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem ⟨μ, hj, rfl⟩

theorem subset_spanIn_center_monomials {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ} {i : Fin P.coordinates.r}
    (hμ : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ})
    (hC : C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)))
    (hII : II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R) :
    II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' {μ + Pi.single i 1} ∪ Set.range P.coordinates.y) := by
  refine hII.trans (idealMul_subset_spanIn hC hμ ?_)
  rintro s hs t rfl
  rcases hs with rfl | ⟨j, -, rfl⟩
  · refine Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem (Or.inl ⟨μ + Pi.single i 1, rfl, ?_⟩)
    rw [monomial_add, logMonomial_single, mul_comm]
  · rw [mul_comm]
    exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn (monomial_mem P.coordinates P.snc μ)
      (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem (Or.inr ⟨P.unit j, rfl⟩))

theorem minimal_exponent_notMem_zeroPart {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) {μ : Fin P.coordinates.r → ℕ} {i : Fin P.coordinates.r}
    (hμ : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ})
    (hC : C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)))
    (hII : II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R) : μ ∉ P.initialSize := by
  intro h0
  have h1 : monomial P.coordinates μ ∈ II R := by
    rw [P.presentation_eq]; exact Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_spanIn_of_mem (Or.inl ⟨μ, h0, rfl⟩)
  obtain ⟨b, hb, hbμ⟩ := Desingularization.WeakFactorization.Principalization.IntrinsicExponents.exists_exponent_le_of_mem_spanIn_monomials_parameters (Desingularization.WeakFactorization.Principalization.IntrinsicExponents.isPoint_of_mem_snc_model hS hR).1 P.coordinates P.snc _ μ
    (subset_spanIn_center_monomials P hμ hC hII h1)
  rw [Set.mem_singleton_iff] at hb
  subst hb
  have := hbμ i
  simp at this

theorem good_center_facts (hMH : MonomialHullEq k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀)
    (hG : GoodCenter X π II ρ₀ C) {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∉ C R) (P : LogMonomialPresentation π II R) :
    ∃ (μ : Fin P.coordinates.r → ℕ) (i : Fin P.coordinates.r), monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ} ∧
      (∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) ∧ (∀ j, j ∈ hullIndices P ↔ μ ∈ P.size j) ∧ (∃ j, j ∈ hullIndices P) ∧
      C R = _root_.Desingularization.LogRegularModels.spanIn R (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)) ∧
      II R ⊆ Desingularization.SemistableReduction.BallPresentations.mulIdeal C (monomialHull π II) R ∧ ρ₀ ≤ Nat.card (hullIndices P) ∧
      (∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b') := by
  obtain ⟨⟨hS, hII, hLM, hM, hRho⟩, hNe, hNp⟩ := h3
  obtain ⟨hJ, hAC⟩ := hG.2.2 R hR h1
  obtain ⟨⟨i, hCi⟩, hsub⟩ := hAC P
  obtain ⟨μ, hμ, hle, hmem⟩ := exists_minimal_monomial_generator hMH hS hR P (hM R hR)
  have hA := mem_active_iff hS hR P hμ hle
  refine ⟨μ, i, hμ, hle, hA, ?_, hCi, hsub, ?_, hNp R hR hJ P⟩
  · rcases hmem with h0 | hj
    · exact absurd h0 (minimal_exponent_notMem_zeroPart hS hR P hμ hCi hsub)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hj
      exact ⟨j, (hA j).2 hj⟩
  · exact (card_active_eq P).symm ▸ hRho R hR hJ.1 P

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
