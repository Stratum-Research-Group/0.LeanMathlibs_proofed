import Desingularization.WeakFactorization.LeadingMonomials.WeightShift
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.LeadingMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

def AtMostOneUnitFactor (T : ToricChartData X N sg R D) (m : Fin X.dim → ℤ) : Prop :=
  ∃ o : Option T.UnitIndex, ∀ j : T.UnitIndex, m j = if o = some j then 1 else 0

theorem atMostOneUnitFactor_of_marked {T : ToricChartData X N sg R D} {m : Fin X.dim → ℤ} (h : T.Marked m) : AtMostOneUnitFactor T m := by
  have h' : ∀ j ∈ T.UnitIndex, m j = 0 := h
  refine ⟨none, fun j => ?_⟩
  rw [if_neg (by simp)]
  exact h' j j.2

theorem atMostOneUnitFactor_variable (T : ToricChartData X N sg R D) (t : Fin X.dim) : AtMostOneUnitFactor T (variableExponent X t) := by
  unfold variableExponent
  by_cases ht : t ∈ T.UnitIndex
  · refine ⟨some ⟨t, ht⟩, fun j => ?_⟩
    by_cases hj : (j : Fin X.dim) = t
    · have hj' : j = ⟨t, ht⟩ := Subtype.ext hj
      subst hj'
      simp
    · have hne : ¬ (some (⟨t, ht⟩ : T.UnitIndex) = some j) := fun h =>
        hj (by rw [← Option.some.inj h])
      rw [if_neg hne, Pi.single_apply, if_neg hj]
  · refine ⟨none, fun j => ?_⟩
    have hj : (j : Fin X.dim) ≠ t := fun h => ht (h ▸ j.2)
    rw [if_neg (by simp), Pi.single_apply, if_neg hj]

private lemma cone_sub_variable {m : Fin X.dim → ℤ} (hm : m ∈ X.exponentCone) {j : Fin X.dim} (hj : 1 ≤ m j) :
    m - variableExponent X j ∈ X.exponentCone := by
  unfold ToricChart.exponentCone at hm ⊢
  simp only [Set.mem_ofPred_eq] at hm ⊢
  intro i hi
  have := hm i hi
  unfold variableExponent
  by_cases h : i = j
  · subst h
    simp only [Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp only [Pi.sub_apply, Pi.single_apply, if_neg h]
    omega

private lemma cone_add {a b : Fin X.dim → ℤ} (ha : a ∈ X.exponentCone) (hb : b ∈ X.exponentCone) :
    a + b ∈ X.exponentCone := by
  unfold ToricChart.exponentCone at ha hb ⊢
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  intro i hi
  simp only [Pi.add_apply]
  have := ha i hi
  have := hb i hi
  omega

theorem exists_atMostOneUnitFactor_le (T : ToricChartData X N sg R D) (hN : 0 < N) {Λ : Finset ℤ} {r : ℕ}
    (hΛ : ∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) (hH : LevelCondition T Λ r) {S : Finset ℤ} (hS : S ⊆ Λ)
    (hcard : S.card + r = Λ.card) :
    ∀ m ∈ X.exponentCone, X.weight m ∈ S → ∃ m' ∈ X.exponentCone, X.weight m' ∈ S ∧ AtMostOneUnitFactor T m' ∧ (∀ i, scaledCoordinate T i m' ≤ scaledCoordinate T i m) ∧
      (∀ j : T.UnitIndex, m' j ≤ m j) := by
  classical
  unfold LevelCondition at hH
  suffices key : ∀ n : ℕ, ∀ m ∈ X.exponentCone, X.weight m ∈ S → (∑ j ∈ T.UnitIndex, (m j).toNat) = n →
      ∃ m' ∈ X.exponentCone, X.weight m' ∈ S ∧ AtMostOneUnitFactor T m' ∧
        (∀ i, scaledCoordinate T i m' ≤ scaledCoordinate T i m) ∧ (∀ j : T.UnitIndex, m' j ≤ m j) from
    fun m hm hmS => key _ m hm hmS rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm hmS hn
  
  have dom : ∀ m', m - m' ∈ X.exponentCone →
      (∀ i, scaledCoordinate T i m' ≤ scaledCoordinate T i m) ∧ (∀ j : T.UnitIndex, m' j ≤ m j) := by
    intro m' hd
    refine ⟨fun i => ?_, fun j' => ?_⟩
    · have := scaledCoordinate_nonneg_of_mem_exponentMonoid T i hd
      rw [map_sub] at this
      linarith
    · have := exponentMonoid_unit_coordinate_nonneg T hd j'
      simp only [Pi.sub_apply] at this
      linarith
  by_cases h0 : ∀ j ∈ T.UnitIndex, m j = 0
  · exact ⟨m, hm, hmS, atMostOneUnitFactor_of_marked h0, fun _ => le_rfl, fun _ => le_rfl⟩
  push Not at h0
  obtain ⟨j, hjU, hj0⟩ := h0
  have hjnn : 0 ≤ m j := exponentMonoid_unit_coordinate_nonneg T hm ⟨j, hjU⟩
  have hjpos : 1 ≤ m j := by omega
  have heC : variableExponent X j ∈ X.exponentCone := variable_mem_exponentMonoid X j
  have heΛ : X.weight (variableExponent X j) ∈ Λ := hΛ j (T.toToricBasis.4 j hjU)
  have hmeC : m - variableExponent X j ∈ X.exponentCone := cone_sub_variable hm hjpos
  by_cases heS : X.weight (variableExponent X j) ∈ S
  · 
    have hsub : m - variableExponent X j ∈ X.exponentCone := hmeC
    obtain ⟨hsc, hu⟩ := dom _ hsub
    exact ⟨_, heC, heS, atMostOneUnitFactor_variable T j, hsc, hu⟩
  · have hS' : insert (X.weight (variableExponent X j)) S ⊆ Λ := Finset.insert_subset heΛ hS
    have hcard' : Λ.card < (insert (X.weight (variableExponent X j)) S).card + r := by
      rw [Finset.card_insert_of_notMem heS]
      omega
    obtain ⟨g, hgC, hgM, hgS', hgmin⟩ := hH _ hS' hcard'
    have hgM' : ∀ j ∈ T.UnitIndex, g j = 0 := hgM
    have hmin : ∀ x ∈ X.exponentCone, X.weight x ∈ insert (X.weight (variableExponent X j)) S →
        ∀ i, scaledCoordinate T i g ≤ scaledCoordinate T i x := fun x hx hxS i =>
      (parameterExponent_le_iff T hN i g x).1 (hgmin x hx hxS i)
    rcases Finset.mem_insert.1 hgS' with hgw | hgS
    · 
      have hm1C : m - variableExponent X j + g ∈ X.exponentCone := cone_add hmeC hgC
      have hm1w : X.weight (m - variableExponent X j + g) = X.weight m := by
        rw [weight_add, weight_sub, hgw]
        ring
      have hm1S : X.weight (m - variableExponent X j + g) ∈ S := hm1w ▸ hmS
      have hm1j : (m - variableExponent X j + g) j = m j - 1 := by
        simp [variableExponent, hgM' j hjU]
      have hm1o : ∀ x ∈ T.UnitIndex.erase j, (m - variableExponent X j + g) x = m x := by
        intro x hx
        have hne : x ≠ j := Finset.ne_of_mem_erase hx
        simp [variableExponent, Pi.single_apply, hne, hgM' x (Finset.mem_of_mem_erase hx)]
      have hsum : (∑ x ∈ T.UnitIndex, ((m - variableExponent X j + g) x).toNat) < n := by
        rw [← hn, ← Finset.add_sum_erase _ _ hjU, ← Finset.add_sum_erase _ _ hjU,
          Finset.sum_congr rfl (fun x hx => by rw [hm1o x hx]), hm1j]
        omega
      obtain ⟨m', hm'C, hm'S, hm'A, hm'sc, hm'u⟩ := ih _ hsum _ hm1C hm1S rfl
      refine ⟨m', hm'C, hm'S, hm'A, fun i => ?_, fun j' => ?_⟩
      · have h1 := hm'sc i
        have h2 := hmin _ heC (Finset.mem_insert_self _ _) i
        have h3 : scaledCoordinate T i (m - variableExponent X j + g) =
            scaledCoordinate T i m - scaledCoordinate T i (variableExponent X j) + scaledCoordinate T i g := by
          rw [map_add, map_sub]
        linarith
      · have h1 := hm'u j'
        have he0 : 0 ≤ variableExponent X j j' := by
          unfold variableExponent
          rw [Pi.single_apply]
          split_ifs <;> norm_num
        have h2 : (m - variableExponent X j + g) j' ≤ m j' := by
          simp only [Pi.add_apply, Pi.sub_apply, hgM' j' j'.2]
          linarith
        linarith
    · 
      refine ⟨g, hgC, hgS, atMostOneUnitFactor_of_marked hgM,
        fun i => hmin m hm (Finset.mem_insert_of_mem hmS) i, fun j' => ?_⟩
      rw [hgM' j' j'.2]
      exact exponentMonoid_unit_coordinate_nonneg T hm j'

end Desingularization.WeakFactorization.LeadingMonomials
