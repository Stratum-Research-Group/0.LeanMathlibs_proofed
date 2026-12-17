import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

def degreeZeroField (G : TorusGrading vk K j) : IntermediateField k K where
  carrier := G.pc 0
  mul_mem' := fun {x y} hx hy => by simpa using G.mul 0 0 x y hx hy
  one_mem' := G.one
  add_mem' := fun hx hy => (G.pc 0).add_mem hx hy
  zero_mem' := (G.pc 0).zero_mem
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
  inv_mem' := fun x hx => by simpa using G.inv 0 x hx

theorem adjoin_component_zero (G : TorusGrading vk K j) : IntermediateField.adjoin k (G.pc 0 : Set K) = degreeZeroField G := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (fun x hx => hx)
  · intro x hx
    exact IntermediateField.subset_adjoin k _ hx

theorem pow_mem_component (G : TorusGrading vk K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) :
    ∀ n : ℕ, x ^ n ∈ G.pc (n • l)
  | 0 => by simpa using G.one
  | n + 1 => by
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ (pow_mem_component G hx n) hx

theorem zpow_mem_component (G : TorusGrading vk K j) {l : Fin j → ℤ} {x : K} (hx : x ∈ G.pc l) (n : ℤ) :
    x ^ n ∈ G.pc (n • l) := by
  cases n with
  | ofNat n => simpa using pow_mem_component G hx n
  | negSucc n =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact G.inv _ _ (pow_mem_component G hx (n + 1))

theorem prod_mem_component (G : TorusGrading vk K j) {ι : Type*} (s : Finset ι) (f : ι → K)
    (l : ι → (Fin j → ℤ)) (h : ∀ i ∈ s, f i ∈ G.pc (l i)) :
    ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem component_ne_bot_of_mem_span (G : TorusGrading vk K j) {l : Fin j → ℤ}
    (hl : l ∈ Submodule.span ℤ {l : Fin j → ℤ | G.pc l ≠ ⊥}) : G.pc l ≠ ⊥ := by
  induction hl using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (Submodule.ne_bot_iff _).mpr ⟨1, G.one, one_ne_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hx
    obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hy
    exact (Submodule.ne_bot_iff _).mpr ⟨a * b, G.mul _ _ _ _ ha hb, mul_ne_zero ha0 hb0⟩
  | smul n x _ hx =>
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hx
    exact (Submodule.ne_bot_iff _).mpr ⟨a ^ n, zpow_mem_component G ha n, zpow_ne_zero n ha0⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedTranscendenceDegree
