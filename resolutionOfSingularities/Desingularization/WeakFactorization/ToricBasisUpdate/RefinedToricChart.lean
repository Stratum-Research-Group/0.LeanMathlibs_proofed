import Desingularization.WeakFactorization.ToricBasisUpdate.UpdatedKinds
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem coe_span_subset_coe_span_of_le {R S : Subalgebra k K} (hRS : R ≤ S) (G : Set K) :
    (Submodule.span R G : Set K) ⊆ Submodule.span S G := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r z _ hz =>
    have e : r • z = (⟨r, hRS r.2⟩ : S) • z := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hz

theorem spanIn_singleton_eq_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {G : Set K} {x : K} (h : _root_.Desingularization.LogRegularModels.spanIn R G = _root_.Desingularization.LogRegularModels.spanIn R {x}) :
    _root_.Desingularization.LogRegularModels.spanIn S G = _root_.Desingularization.LogRegularModels.spanIn S {x} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  have hRG : Submodule.span R G = Submodule.span R {x} := SetLike.coe_injective h
  have hxG : x ∈ (Submodule.span S G : Set K) :=
    coe_span_subset_coe_span_of_le hRS G (by rw [hRG]; exact Submodule.subset_span rfl)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    have hg' : g ∈ (Submodule.span R {x} : Set K) := by rw [← hRG]; exact Submodule.subset_span hg
    exact coe_span_subset_coe_span_of_le hRS {x} hg'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hxG

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
  (Tc : Finset (BasisIndex T.toToricBasis)) (t0 : BasisIndex T.toToricBasis) (U : BasisIndex T.toToricBasis → Prop)

theorem coefficient_nonneg_of_weight_eq (hTc : ∀ s ∈ Tc, originalKind s ≠ 2) (hK : KeyCondition T.toToricBasis Tc) (t : BasisIndex T.toToricBasis)
    (ht : updatedKind T.toToricBasis Tc t0 U t = 0) (j : Fin X.dim) (hj : IsVariableCoordinate X j) (m : Fin X.dim → ℤ) (hm : m ∈ X.exponentCone)
    (hw : X.weight m = X.weight (variableExponent X j)) : 0 ≤ updatedCoefficient T.toToricBasis Tc t0 t (m - variableExponent X j) := by
  have hw0 : X.weight (m - variableExponent X j) = 0 := by rw [weight_sub, hw, sub_self]
  have hcoord : ∀ i, 0 ≤ T.coefficients (.inl i) (m - variableExponent X j) :=
    fun i => T.second_condition i j hj m hm hw
  have hunit : ∀ j' : T.UnitIndex, (j' : Fin X.dim) ≠ j →
      0 ≤ T.coefficients (.inr (.inl j')) (m - variableExponent X j) := by
    intro j' hne
    have hu : T.unitShifted j' (m - variableExponent X j) = (m - variableExponent X j) j' :=
      T.unit_exponent j' _ hw0
    have hv : variableExponent X j j' = 0 := by
      unfold variableExponent
      exact Pi.single_eq_of_ne hne 1
    change 0 ≤ T.unitShifted j' (m - variableExponent X j)
    rw [hu, Pi.sub_apply, hv, sub_zero]
    exact hm j' (T.finite_index j' j'.2).2
  rcases updatedKind_cases T.toToricBasis Tc t0 (by decide : (0 : Fin 3) ≠ 2) ht with h0 | ⟨h0, -, hk⟩
  · subst h0
    rw [updatedCoefficient_pivot_apply]
    by_cases hJ : ∃ j' : T.UnitIndex, (j' : Fin X.dim) = j ∧ (.inr (.inl j') : BasisIndex T.toToricBasis) ∈ Tc
    · obtain ⟨j', rfl, hj'⟩ := hJ
      exact hK j' hj' m hm hw
    · simp only [not_exists, not_and] at hJ
      refine Finset.sum_nonneg fun s hs => ?_
      rcases s with i | j' | l
      · exact hcoord i
      · exact hunit j' fun e => hJ j' e hs
      · exact ((hTc _ hs) rfl).elim
  · rw [updatedCoefficient_of_ne T.toToricBasis Tc t0 h0]
    rcases t with i | j' | l
    · exact hcoord i
    · simp [originalKind] at hk
    · simp [originalKind] at hk

theorem newKind_parameter_ne_two (ht0 : t0 ∈ Tc) (i : Fin (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.numCoords) :
    updatedKind T.toToricBasis Tc t0 U ((updatedBasis T.toToricBasis Tc t0 U ht0).sumToIndex (.inl i)) ≠ 2 := by
  have h : updatedKind T.toToricBasis Tc t0 U ((updatedBasis T.toToricBasis Tc t0 U ht0).sumToIndex (.inl i)) = 0 :=
    (updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_coordinate i
  rw [h]
  decide

theorem newKind_unit_ne_two (ht0 : t0 ∈ Tc) (j : (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.UnitIndex) :
    updatedKind T.toToricBasis Tc t0 U ((updatedBasis T.toToricBasis Tc t0 U ht0).sumToIndex (.inr (.inl j))) ≠ 2 := by
  have h : updatedKind T.toToricBasis Tc t0 U ((updatedBasis T.toToricBasis Tc t0 U ht0).sumToIndex (.inr (.inl j))) = 1 :=
    (updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_unit j
  rw [h]
  decide

noncomputable def refinedToricChart (ht0 : t0 ∈ Tc) (hTc : ∀ s ∈ Tc, originalKind s ≠ 2) (hK : KeyCondition T.toToricBasis Tc)
    (S : Subalgebra k K) (DS : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hRS : R ≤ S)
    (hloc : S ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis.exponentSet))
    (hxn : ∀ t, updatedKind T.toToricBasis Tc t0 U t ≠ 2 → X.monomial (updatedVector T.toToricBasis Tc t0 t) ∈ _root_.Desingularization.LogRegularModels.nonUnits S)
    (hbd : _root_.Desingularization.LogRegularModels.radical S (DS S) = _root_.Desingularization.LogRegularModels.radical S {(∏ t ∈ Finset.univ.filter (fun t => updatedKind T.toToricBasis Tc t0 U t = 0),
      X.monomial (updatedVector T.toToricBasis Tc t0 t))}) : ToricChartData X N sg S DS where
  toToricBasis := (updatedBasis T.toToricBasis Tc t0 U ht0).toricBasis
  weightMap := T.weightMap
  weightMap_spec := T.weightMap_spec
  base_condition := fun m hm hw => by
    rw [KindedBasis.toricBasis_weightZeroMonoid]
    exact ⟨hw, fun t ht => updatedCoefficient_nonneg T.toToricBasis Tc t0 hTc m
      ((mem_weightZeroMonoid_iff_originalKind T.toToricBasis m).1 (T.base_condition m hm hw)).2 t ht⟩
  localized := hloc
  coordinate_nonunit := fun i => hxn _ (by
    have := (updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_coordinate i
    exact fun e => absurd (this.symm.trans e) (by decide))
  unit_nonzero := fun j => hxn _ (by
    have := (updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_unit j
    exact fun e => absurd (this.symm.trans e) (by decide))
  boundary := by rw [KindedBasis.prod_toricBasis_coordinateMonomials]; exact hbd
  unit_exponent := fun j m hm => by
    rw [KindedBasis.toricBasis_unitCoordinate]
    have hk := (updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_unit j
    have h0 : (.inr (.inl ⟨j.1, ((updatedBasis T.toToricBasis Tc t0 U ht0).mem_unitIndices.1 j.2).1⟩) : BasisIndex T.toToricBasis) ≠ t0 := by
      intro e
      have hk' : updatedKind T.toToricBasis Tc t0 U
          (.inr (.inl ⟨j.1, ((updatedBasis T.toToricBasis Tc t0 U ht0).mem_unitIndices.1 j.2).1⟩)) = 1 := hk
      rw [e, updatedKind_pivot] at hk'; exact absurd hk' (by decide)
    show updatedCoefficient T.toToricBasis Tc t0 _ m = m j
    rw [updatedCoefficient_of_ne T.toToricBasis Tc t0 h0]
    exact T.unit_exponent ⟨j.1, _⟩ m hm
  weightMap_finite := fun j hj => T.weightMap_finite j (KindedBasis.toricBasis_unitIndices_subset _ hj)
  unit_eq := spanIn_singleton_eq_of_le hRS T.unit_eq
  second_condition := fun i j hj m hm hw => coefficient_nonneg_of_weight_eq T Tc t0 U hTc hK _ ((updatedBasis T.toToricBasis Tc t0 U ht0).kind_sumToIndex_coordinate i) j hj m hm hw
  third_condition := fun e he => by
    have h := (coordinates_nonneg_iff_originalKind T.toToricBasis _).1 (T.third_condition e he)
    exact ⟨fun i => updatedCoefficient_nonneg T.toToricBasis Tc t0 hTc _ h _ (newKind_parameter_ne_two T Tc t0 U ht0 i),
      fun j => updatedCoefficient_nonneg T.toToricBasis Tc t0 hTc _ h _ (newKind_unit_ne_two T Tc t0 U ht0 j)⟩
  third_condition_strong := by
    obtain ⟨e, he, hs, hx, hu⟩ := T.third_condition_strong
    have h := originalCoefficients_eq_zero T.toToricBasis _ ⟨hx, hu⟩
    exact ⟨e, he, hs, fun i => updatedCoefficient_eq_zero T.toToricBasis Tc t0 hTc _ h _ (newKind_parameter_ne_two T Tc t0 U ht0 i),
      fun j => updatedCoefficient_eq_zero T.toToricBasis Tc t0 hTc _ h _ (newKind_unit_ne_two T Tc t0 U ht0 j)⟩

end

end Desingularization.WeakFactorization.ToricBasisUpdate
