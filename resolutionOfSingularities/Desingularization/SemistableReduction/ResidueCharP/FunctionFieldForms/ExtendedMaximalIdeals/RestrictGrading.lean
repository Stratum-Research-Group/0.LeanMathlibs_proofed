import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.GradedComponent
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private def submoduleComapInclusion (L : FunctionFieldForm g K) (N : Submodule g.Eb K) : Submodule L.E L.FormField where
  carrier := {x | L.incl x ∈ N}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_add] at *; exact N.add_mem ha hb
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact N.zero_mem
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, Algebra.smul_def, map_mul, L.compat] at *
    rw [← Algebra.smul_def]; exact N.smul_mem _ hx

theorem algebraMap_mem_gradedComponent_zero (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (c : L.E) :
    algebraMap L.E L.FormField c ∈ L.gradedComponent G 0 := by
  show L.incl (algebraMap L.E L.FormField c) ∈ G.pc 0
  rw [L.compat, Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem _ G.one

theorem one_mem_gradedComponent_zero (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) : (1 : L.FormField) ∈ L.gradedComponent G 0 := by
  show L.incl 1 ∈ G.pc 0
  rw [map_one]; exact G.one

theorem mul_mem_gradedComponent_add (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l l' : Fin j → ℤ) (x y : L.FormField)
    (hx : x ∈ L.gradedComponent G l) (hy : y ∈ L.gradedComponent G l') : x * y ∈ L.gradedComponent G (l + l') := by
  show L.incl (x * y) ∈ G.pc (l + l')
  rw [map_mul]; exact G.mul l l' _ _ hx hy

theorem inv_mem_gradedComponent_neg (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l : Fin j → ℤ) (x : L.FormField)
    (hx : x ∈ L.gradedComponent G l) : x⁻¹ ∈ L.gradedComponent G (-l) := by
  show L.incl x⁻¹ ∈ G.pc (-l)
  rw [map_inv₀]; exact G.inv l _ hx

theorem iSupIndep_gradedComponent (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) : iSupIndep (L.gradedComponent G) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (l : Fin j → ℤ) (_ : l ≠ i), L.gradedComponent G l) ≤ submoduleComapInclusion L (⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l) :=
    iSup_le fun l => iSup_le fun hl => fun z hz =>
      (le_iSup_of_le l (le_iSup_of_le hl le_rfl) : G.pc l ≤ ⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l) hz
  have h2 : L.incl x ∈ ⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l := h1 hx'
  have h3 : L.incl x = 0 := (Submodule.disjoint_def.1 (G.indep i)) _ hx h2
  exact (map_eq_zero L.incl).1 h3

theorem mul_mem_iSup_gradedComponent (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) {x y : L.FormField}
    (hx : x ∈ ⨆ l, L.gradedComponent G l) (hy : y ∈ ⨆ l, L.gradedComponent G l) : x * y ∈ ⨆ l, L.gradedComponent G l := by
  have h : (⨆ l, L.gradedComponent G l) * (⨆ l, L.gradedComponent G l) ≤ ⨆ l, L.gradedComponent G l := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun i' => ?_
    exact Submodule.mul_le.2 fun a ha b hb => Submodule.mem_iSup_of_mem (i + i') (mul_mem_gradedComponent_add L G i i' a b ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

theorem mem_iSup_gradedComponent_of_mem_adjoin (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (S : Set L.FormField)
    (hS : ∀ x ∈ S, ∃ l, x ∈ L.gradedComponent G l) {x : L.FormField} (hx : x ∈ Algebra.adjoin L.valuation.integer S) : x ∈ ⨆ l, L.gradedComponent G l := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨l, hl⟩ := hS x hx; exact Submodule.mem_iSup_of_mem l hl
  | algebraMap c =>
    have hc : algebraMap L.valuation.integer L.FormField c = algebraMap L.E L.FormField (c : L.E) := rfl
    rw [hc]
    exact Submodule.mem_iSup_of_mem 0 (algebraMap_mem_gradedComponent_zero L G _)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_iSup_gradedComponent L G hx hy

def FunctionFieldForm.restrictGrading (L : FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j)
    (hfr : ∀ x : L.FormField, ∃ a ∈ ⨆ l, L.gradedComponent G l, ∃ b ∈ ⨆ l, L.gradedComponent G l, b ≠ 0 ∧ x = a / b) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading L.valuation L.FormField j where
  pc := L.gradedComponent G
  one := one_mem_gradedComponent_zero L G
  mul := mul_mem_gradedComponent_add L G
  inv := inv_mem_gradedComponent_neg L G
  indep := iSupIndep_gradedComponent L G
  frac := hfr
end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {F : Type u} [Field F] [Algebra k F]

theorem isHomogeneousSubalgebra_adjoin {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading vk F j) (S : Set F) (hS : ∀ x ∈ S, ∃ l, x ∈ G.pc l) :
    G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer S) := by
  set A := Algebra.adjoin vk.integer S with hA
  set N : Submodule vk.integer F := ⨆ l, (G.pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule A with hN
  have hmul : N * N ≤ N := by
    rw [hN, Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun i' => ?_
    refine Submodule.mul_le.2 fun a ha b hb => Submodule.mem_iSup_of_mem (i + i') ?_
    rw [Submodule.mem_inf] at ha hb ⊢
    exact ⟨G.mul i i' a b ha.1 hb.1, A.mul_mem ha.2 hb.2⟩
  intro x hx
  change x ∈ A at hx
  change x ∈ N
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := hS x hx
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨hl, Algebra.subset_adjoin hx⟩)
  | algebraMap c =>
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨?_, A.algebraMap_mem c⟩)
    have hc : algebraMap vk.integer F c = algebraMap k F (c : k) := rfl
    show algebraMap vk.integer F c ∈ G.pc 0
    rw [hc, Algebra.algebraMap_eq_smul_one]
    exact (G.pc 0).smul_mem _ G.one
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | mul x y _ _ hx hy => exact hmul (Submodule.mul_mem_mul hx hy)
end

end Desingularization.SemistableReduction.LevelIdeals
