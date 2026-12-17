import Mathlib

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def evalSubValuationLt (A B : Fin 2 → Ω) (r : ℝ≥0) (hr : 0 < r) : AddSubgroup (MvPolynomial (Fin 2) k) where
  carrier := {q | w (aeval A q - aeval B q) < r}
  zero_mem' := by simpa using hr
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    have e : aeval A a + aeval A b - (aeval B a + aeval B b) =
        (aeval A a - aeval B a) + (aeval A b - aeval B b) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, map_neg] at *
    have e : -aeval A a - -aeval B a = -(aeval A a - aeval B a) := by ring
    rw [e, Valuation.map_neg]; exact ha

def evalValuationLtOne (A : Fin 2 → Ω) : AddSubgroup (MvPolynomial (Fin 2) k) where
  carrier := {q | w (aeval A q) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, map_neg, Valuation.map_neg] at *
    exact ha

theorem exists_mem_add_not_mem_of_not_finiteIndex {G : Type*} [AddCommGroup G] (I : AddSubgroup G) (g₀ : G) {ι : Type*} (s : Finset ι)
    (H : ι → AddSubgroup G) (hH : ∀ i ∈ s, ¬ ((H i).addSubgroupOf I).FiniteIndex) :
    ∃ x ∈ I, ∀ i ∈ s, g₀ + x ∉ H i := by
  classical
  by_contra hc
  push Not at hc
  let g : ι → I := fun i => if h : ∃ y : I, g₀ + (y : G) ∈ H i then h.choose else 0
  open scoped Pointwise in
  have hcov : ⋃ i ∈ s, g i +ᵥ (((H i).addSubgroupOf I : AddSubgroup I) : Set I) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi, hx⟩ := hc x x.2
    have hex : ∃ y : I, g₀ + (y : G) ∈ H i := ⟨x, hx⟩
    have hg : g i = hex.choose := dif_pos hex
    have hy := hex.choose_spec
    refine Set.mem_biUnion hi ?_
    rw [mem_leftAddCoset_iff, SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf, hg]
    have e : ((-hex.choose + x : I) : G) = (g₀ + (x : G)) - (g₀ + (hex.choose : G)) := by
      push_cast; abel
    rw [e]; exact sub_mem hx hy
  obtain ⟨i, hi, hfi⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcov
  exact hH i hi hfi

theorem not_finiteIndex_of_le {G : Type*} [AddCommGroup G] {I H H' : AddSubgroup G} (hle : H ≤ H')
    (h : ¬ (H'.addSubgroupOf I).FiniteIndex) : ¬ (H.addSubgroupOf I).FiniteIndex := by
  intro hH
  have := hH
  exact h (AddSubgroup.finiteIndex_of_le (AddSubgroup.addSubgroupOf_mono I hle))

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation
