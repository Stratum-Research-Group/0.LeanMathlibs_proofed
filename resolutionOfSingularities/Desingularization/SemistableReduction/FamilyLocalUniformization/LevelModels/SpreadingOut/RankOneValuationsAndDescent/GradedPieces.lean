import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedModelChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelChartOverCurve
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

private def formFieldSubmoduleComap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (N : Submodule g.Eb K) : Submodule kk L.formField where
  carrier := {x | L.incl x ∈ N}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact N.add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact N.zero_mem
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, L.compat] at *
    rw [← Algebra.smul_def]; exact N.smul_mem _ hx

theorem mem_gradedPiece_zero_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) {y : L.formField} (hy : y ∈ L.subfieldIntegers) : y ∈ L.gradedPiece G 0 := by
  obtain ⟨x, _, _, hx⟩ := hy
  show L.incl y ∈ G.pc 0
  rw [hx, Algebra.algebraMap_eq_smul_one]
  exact (G.pc 0).smul_mem _ G.one

theorem one_mem_gradedPiece_zero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) : (1 : L.formField) ∈ L.gradedPiece G 0 := by
  show L.incl 1 ∈ G.pc 0
  rw [map_one]; exact G.one

theorem mul_mem_gradedPiece_add (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l l' : Fin j → ℤ) (x y : L.formField)
    (hx : x ∈ L.gradedPiece G l) (hy : y ∈ L.gradedPiece G l') : x * y ∈ L.gradedPiece G (l + l') := by
  show L.incl (x * y) ∈ G.pc (l + l')
  rw [map_mul]; exact G.mul l l' _ _ hx hy

theorem inv_mem_gradedPiece_neg (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (l : Fin j → ℤ) (x : L.formField)
    (hx : x ∈ L.gradedPiece G l) : x⁻¹ ∈ L.gradedPiece G (-l) := by
  show L.incl x⁻¹ ∈ G.pc (-l)
  rw [map_inv₀]; exact G.inv l _ hx

theorem iSupIndep_gradedPiece (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) : iSupIndep (L.gradedPiece G) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (⨆ (l : Fin j → ℤ) (_ : l ≠ i), L.gradedPiece G l) ≤ formFieldSubmoduleComap L (⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l) :=
    iSup_le fun l => iSup_le fun hl => fun z hz =>
      (le_iSup_of_le l (le_iSup_of_le hl le_rfl) : G.pc l ≤ ⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l) hz
  have h2 : L.incl x ∈ ⨆ (l : Fin j → ℤ) (_ : l ≠ i), G.pc l := h1 hx'
  have h3 : L.incl x = 0 := (Submodule.disjoint_def.1 (G.indep i)) _ hx h2
  exact (map_eq_zero L.incl).1 h3

theorem mul_mem_iSup_gradedPiece (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) {x y : L.formField}
    (hx : x ∈ ⨆ l, L.gradedPiece G l) (hy : y ∈ ⨆ l, L.gradedPiece G l) : x * y ∈ ⨆ l, L.gradedPiece G l := by
  have h : (⨆ l, L.gradedPiece G l) * (⨆ l, L.gradedPiece G l) ≤ ⨆ l, L.gradedPiece G l := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun i' => ?_
    exact Submodule.mul_le.2 fun a ha b hb => Submodule.mem_iSup_of_mem (i + i') (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_gradedPiece_add L G i i' a b ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

theorem mem_iSup_gradedPiece_of_mem_adjoin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {j : ℕ} (G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.TorusGrading g.vE K j) (S : Set L.formField)
    (hS : ∀ x ∈ S, ∃ l, x ∈ L.gradedPiece G l) {x : L.formField} (hx : x ∈ Algebra.adjoin kk S) : x ∈ ⨆ l, L.gradedPiece G l := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨l, hl⟩ := hS x hx; exact Submodule.mem_iSup_of_mem l hl
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_gradedPiece_zero L G))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_iSup_gradedPiece L G hx hy
end

theorem gradingDescendsToLevelField : Desingularization.SemistableReduction.LevelSubrings.GradingDescendsToLevelField.{u} := by
  intro kk _ _ g K _ _ L j G A T hA hAT hT
  have hl1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L T
  rw [← hAT] at hl1
  refine ⟨{ pc := L.gradedPiece G, one := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_gradedPiece_zero L G, mul := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mul_mem_gradedPiece_add L G, inv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_gradedPiece_neg L G, indep := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.iSupIndep_gradedPiece L G,
            frac := ?_ }, fun _ => rfl⟩
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_comapSubalgebra L hl1.1 hA.2.1 x
  rw [hl1.2] at ha hb
  have hS : ∀ x ∈ L.subfieldIntegers ∪ (T : Set L.formField), ∃ l, x ∈ L.gradedPiece G l := by
    rintro x (hx | hx)
    · exact ⟨0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_gradedPiece_zero_of_mem_subfieldIntegers L G hx⟩
    · exact hT x hx
  exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_iSup_gradedPiece_of_mem_adjoin L G _ hS ha, b, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_iSup_gradedPiece_of_mem_adjoin L G _ hS hb, hb0, hx⟩

theorem modelChartAwayIsInvariant : Desingularization.SemistableReduction.LevelSubrings.ModelChartAwayIsInvariant.{u} := by
  intro kk _ _ g K _ _ L j G G' hG c T hT hF t ht
  have hgr := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties kk
  have hO0 : ∀ x ∈ c.Oc, x ∈ G'.pc 0 := fun x hx => by rw [hG]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_gradedPiece_zero_of_mem_subfieldIntegers L G (c.le hx)
  have hOc : G'.IsInvariant c.Oc := fun x hx =>
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨hO0 x hx, hx⟩)
  have hTh : ∀ f ∈ (T : Set L.formField), Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G' f := fun f hf => by
    obtain ⟨l, hl⟩ := hT f hf
    exact ⟨l, by rw [hG]; exact hl⟩
  have heq : c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField) = Algebra.adjoin kk ((c.Oc : Set L.formField) ∪ (T : Set L.formField)) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  have h1 : G'.IsInvariant (c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField)) := by
    rw [heq]; exact hgr.adjoin hOc hTh
  have hfg : (c.Oc ⊔ Algebra.adjoin kk (T : Set L.formField)).FG := c.fg.sup (Subalgebra.fg_adjoin_finset T)
  have h2 : G'.IsInvariant (c.modelChart T) := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant kk h1 hfg hF
  refine hgr.adjoin h2 ?_
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst hf
  exact ⟨-0, G'.inv 0 t (hO0 t ht)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
