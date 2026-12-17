import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
universe u

theorem range_append {K : Type u} {m n : ℕ} (u : Fin m → K) (w : Fin n → K) :
    Set.range (Fin.append u w) = Set.range u ∪ Set.range w := by
  ext z
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left u w i).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right u w j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd _ i, Fin.append_left u w i⟩
    · exact ⟨Fin.natAdd _ j, Fin.append_right u w j⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem prod_zpow_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) :
    (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j : Kˣ) = e i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

theorem prod_zpow_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    (∏ j, e j ^ (a + b) j : Kˣ) = (∏ j, e j ^ a j) * ∏ j, e j ^ b j := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by simp [zpow_add]

theorem exists_regularSystemOfParameters_of_isSncAt {π : IdealSheaf k K} {R : Subalgebra k K} (h : IsSncAt π R) :
    ∃ (r c : ℕ) (x : Fin r → K) (y : Fin c → K), (∀ i, x i ∈ R) ∧ (∀ i, x i ≠ 0) ∧ (∀ j, y j ∈ R) ∧
      nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y) ∧ ringKrullDim R = ((r + c : ℕ) : WithBot ℕ∞) := by
  obtain ⟨C, hC⟩ := h
  have hsQ : ∀ i, (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ∈ C.Q := fun i =>
    (hC _).2 fun j => by by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  have hxR : ∀ i, ((C.e i : Kˣ) : K) ∈ R := fun i => by
    have := C.mem _ (hsQ i)
    rwa [prod_zpow_single] at this
  refine ⟨C.r, C.c, fun i => (C.e i : K), C.y, hxR, fun i => Units.ne_zero _, C.yR, ?_, C.dim⟩
  rw [C.maxl]
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.union_subset ?_ fun z hz => Submodule.subset_span (Or.inr hz))
    rintro _ ⟨a, haQ, ha0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
    have hpos : ∀ j, 0 ≤ a j := (hC a).1 haQ
    have hai : 1 ≤ a i := by
      have := hpos i
      simp at hi
      omega
    set a' : Fin C.r → ℤ := a - Pi.single i 1
    have ha'Q : a' ∈ C.Q := (hC a').2 fun j => by
      by_cases hj : j = i
      · subst hj
        simp [a']
        omega
      · simp [a', Pi.single_apply, hj, hpos j]
    have hsplit : a = Pi.single i 1 + a' := by simp [a']
    have hm' := C.mem _ ha'Q
    have e : ((∏ j, C.e j ^ a j : Kˣ) : K) = ((∏ j, C.e j ^ a' j : Kˣ) : K) * (C.e i : K) := by
      conv_lhs => rw [hsplit, prod_zpow_add, prod_zpow_single]
      rw [Units.val_mul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hm'⟩ : R) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  · refine Submodule.span_le.2 (Set.union_subset ?_ fun z hz => Submodule.subset_span (Or.inr hz))
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, hsQ i, ?_, by rw [prod_zpow_single]⟩)
    intro h0
    have := congrFun h0 i
    simp at this

theorem isSncAt_of_regularSystemOfParameters {π : IdealSheaf k K} {R : Subalgebra k K} {r c' : ℕ} (x : Fin r → K) (y' : Fin c' → K)
    (hy : ∀ j, y' j ∈ R) (hmax : nonUnitsIn R = spanIn R (x '' {i | x i ∈ nonUnitsIn R} ∪ Set.range y'))
    (hdim : ringKrullDim R = ((Nat.card {i // x i ∈ nonUnitsIn R} + c' : ℕ) : WithBot ℕ∞)) (h1 : (1 : K) ∈ π R) :
    IsSncAt π R := by
  let V := {i // x i ∈ nonUnitsIn R}
  let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  let z : Fin (Nat.card V + c') → K := Fin.append (fun l => x (e l)) y'
  have hz : Set.range z = x '' {i | x i ∈ nonUnitsIn R} ∪ Set.range y' := by
    rw [range_append]
    congr 1
    ext w
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨e l, (e l).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm ⟨i, hi⟩, by simp⟩
  have hzR : ∀ l, z l ∈ R := by
    intro l
    induction l using Fin.addCases with
    | left l =>
      simp only [z, Fin.append_left]
      exact (e l).2.1
    | right j =>
      simp only [z, Fin.append_right]
      exact hy j
  rw [← hz] at hmax
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogCoordinates.exists_logCoordinates_of_regular_of_one_mem z hzR hmax hdim h1
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
