import Desingularization.SemistableReduction.StableCharts.EvalZeroFirstVariables
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts MvPolynomial

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem aeval_mem_adjoin_range {κ : Type} (u : κ → Ω) (F : MvPolynomial κ k) :
    aeval u F ∈ Algebra.adjoin k (Set.range u) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨F, rfl⟩

variable (w) in
def smallValueIdeal {κ : Type} (u : κ → Ω) (hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1) :
    Ideal (MvPolynomial κ k) where
  carrier := {F | w (aeval u F) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c {a} ha => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at ha ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (zero_le) (hS _ (aeval_mem_adjoin_range u c))) ha

theorem mem_smallValueIdeal_iff {κ : Type} {u : κ → Ω} {hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1}
    {F : MvPolynomial κ k} : F ∈ smallValueIdeal w u hS ↔ w (aeval u F) < 1 := Iff.rfl

theorem smallValueIdeal_isPrime {κ : Type} (u : κ → Ω) (hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1) :
    (smallValueIdeal w u hS).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : MvPolynomial κ k) ∈ smallValueIdeal w u hS := h ▸ Submodule.mem_top
    rw [mem_smallValueIdeal_iff] at h1
    simp at h1
  · rw [mem_smallValueIdeal_iff, map_mul, map_mul] at hab
    by_contra hn
    rw [not_or] at hn
    obtain ⟨hna, hnb⟩ := hn
    rw [mem_smallValueIdeal_iff, not_lt] at hna hnb
    have ha := le_antisymm (hS _ (aeval_mem_adjoin_range u a)) hna
    have hb := le_antisymm (hS _ (aeval_mem_adjoin_range u b)) hnb
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
