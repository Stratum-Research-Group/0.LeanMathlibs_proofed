import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.PresentationsOverForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K)

theorem FunctionFieldForm.exists_lt_one_forall_nonunitsIn_le_of_span (R : Subalgebra g.vE.integer K) (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) (hw : w.HasCenter R) {m : ℕ}
    (gs : Fin m → L.FormField) (hg : ∀ i, gs i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R))
    (hspan : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R), ∃ r : Fin m → L.FormField, (∀ i, r i ∈ L.restrictSubalgebra R) ∧ x = ∑ i, r i * gs i) :
    ∃ c : ℝ, c < 1 ∧ ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R), w.v (L.incl x) ≤ c := by
  have hgR : ∀ i, L.incl (gs i) ∈ R := fun i => (hg i).1
  have hglt : ∀ i, w.v (L.incl (gs i)) < 1 := fun i => by
    refine ((hw.2 _ (hgR i)).2).2 fun hu => (hg i).2 ⟨(hg i).1, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩
    show L.incl (gs i)⁻¹ ∈ R
    rw [map_inv₀]; exact hu.2.2
  let c : ℝ≥0 := Finset.univ.sup fun i => (⟨w.v (L.incl (gs i)), w.nonneg _⟩ : ℝ≥0)
  have hc : c < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => by
    show (⟨w.v (L.incl (gs i)), w.nonneg _⟩ : ℝ≥0) < 1
    exact NNReal.coe_lt_coe.1 (hglt i)
  have hle : ∀ i, w.v (L.incl (gs i)) ≤ c := fun i => by
    have : (⟨w.v (L.incl (gs i)), w.nonneg _⟩ : ℝ≥0) ≤ c := Finset.le_sup (f := fun i =>
      (⟨w.v (L.incl (gs i)), w.nonneg _⟩ : ℝ≥0)) (Finset.mem_univ i)
    exact_mod_cast this
  refine ⟨c, by exact_mod_cast hc, fun x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hspan x hx
  rw [map_sum]
  have key : ∀ s : Finset (Fin m), (∑ i ∈ s, L.incl (r i * gs i)) ∈ R ∧ w.v (∑ i ∈ s, L.incl (r i * gs i)) ≤ c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨R.zero_mem, by
        have h0 : w.v 0 = 0 := (w.supp 0 (hw.1 R.zero_mem)).2 fun hu => hu.2.1 rfl
        rw [h0]; exact c.2⟩
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      have hjR : L.incl (r j * gs j) ∈ R := by rw [map_mul]; exact R.mul_mem (hr j) (hgR j)
      refine ⟨R.add_mem hjR ih.1, le_trans (w.add _ (hw.1 hjR) _ (hw.1 ih.1)) (max_le ?_ ih.2)⟩
      rw [map_mul, w.mul _ (hw.1 (hr j)) _ (hw.1 (hgR j))]
      calc w.v (L.incl (r j)) * w.v (L.incl (gs j)) ≤ 1 * c :=
            mul_le_mul (hw.2 _ (hr j)).1 (hle j) (w.nonneg _) zero_le_one
        _ = c := one_mul _
  exact (key Finset.univ).2
end

end Desingularization.SemistableReduction.LevelIdeals
