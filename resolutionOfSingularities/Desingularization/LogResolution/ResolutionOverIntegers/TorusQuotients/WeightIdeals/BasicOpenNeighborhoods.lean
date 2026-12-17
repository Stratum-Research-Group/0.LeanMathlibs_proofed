import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitsWithWeights
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

theorem away_le_away_mul {a b : K''} (ha : a ∈ E) (hb : b ∈ E) (hab : a * b ≠ 0) : away E a ≤ away E (a * b) := by
  apply AwayLocalization.away_le (AwayLocalization.le_away E _)
  have : a⁻¹ = b * (a * b)⁻¹ := by
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    field_simp
  rw [this]
  exact (away E (a * b)).mul_mem (AwayLocalization.le_away E _ hb) (AwayLocalization.inv_mem_away E _)

def HasBasicOpenNeighborhood (mm : Ideal E) (Q : Subalgebra k K'' → Prop) : Prop :=
  ∃ a : E, a ∈ (weightSubmodule (K' := K') T E) 0 ∧ a ∉ mm ∧ Q (away E (a : K''))

def IsUpwardClosed (Q : Subalgebra k K'' → Prop) : Prop := ∀ A B : Subalgebra k K'', A ≤ B → Q A → Q B

theorem coe_ne_zero_of_not_mem {mm : Ideal E} {a : E} (ha : a ∉ mm) : (a : K'') ≠ 0 := by
  intro h
  apply ha
  rw [show a = 0 from Subtype.ext h]
  exact mm.zero_mem

theorem hasBasicOpenNeighborhood_and {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {Q1 Q2 : Subalgebra k K'' → Prop}
    (h1m : IsUpwardClosed Q1) (h2m : IsUpwardClosed Q2) (h1 : HasBasicOpenNeighborhood (K' := K') (T := T) mm Q1)
    (h2 : HasBasicOpenNeighborhood (K' := K') (T := T) mm Q2) : HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => Q1 A ∧ Q2 A) := by
  obtain ⟨a, ha0, ham, ha⟩ := h1
  obtain ⟨b, hb0, hbm, hb⟩ := h2
  have hab : a * b ∉ mm := fun h => by
    rcases (hm.isPrime).mem_or_mem h with h | h
    · exact ham h
    · exact hbm h
  have hab0 := coe_ne_zero_of_not_mem hab
  refine ⟨a * b, by simpa using SetLike.GradedMul.mul_mem ha0 hb0, hab, ?_, ?_⟩
  · exact h1m _ _ (away_le_away_mul a.2 b.2 hab0) ha
  · have := away_le_away_mul b.2 a.2 (by rw [mul_comm]; exact hab0)
    rw [mul_comm] at this
    exact h2m _ _ this hb

theorem hasBasicOpenNeighborhood_true {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) :
    HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun _ => True) :=
  ⟨1, SetLike.GradedOne.one_mem, fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h), trivial⟩

theorem hasBasicOpenNeighborhood_finset_forall {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {ι : Type*} (s : Finset ι)
    (Q : ι → Subalgebra k K'' → Prop) (hQm : ∀ i, IsUpwardClosed (Q i))
    (h : ∀ i ∈ s, HasBasicOpenNeighborhood (K' := K') (T := T) mm (Q i)) :
    HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => ∀ i ∈ s, Q i A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, h1, h2, -⟩ := hasBasicOpenNeighborhood_true hm
    exact ⟨a, h1, h2, fun i hi => absurd hi (by simp)⟩
  | insert j s hj ih =>
    have hrest := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hmono : IsUpwardClosed (fun A => ∀ i ∈ s, Q i A) := fun A B hAB hA i hi => hQm i A B hAB (hA i hi)
    obtain ⟨a, ha0, ham, ha1, ha2⟩ := hasBasicOpenNeighborhood_and hm (hQm j) hmono (h j (Finset.mem_insert_self _ _)) hrest
    refine ⟨a, ha0, ham, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha1
    · exact ha2 i hi

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
