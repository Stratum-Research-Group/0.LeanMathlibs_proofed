import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelFormPresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem ideal_stable_iff_form_stable : IdealStableIffFormStable.{u} := by
  intro kk _ g K _ _ L p p' R I hD _ hEq hI
  obtain ⟨h, -, -, hc⟩ := hD
  constructor
  · intro hK f hf d
    show L.incl _ ∈ I
    rw [hc f d]
    exact hK _ hf _
  · intro hK
    set M : Submodule R K := Submodule.span R (L.incl '' L.comapSet I) with hM
    have hIM : ∀ x, x ∈ I ↔ x ∈ M := by
      intro x
      unfold IsIdealDefinedOver FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hI
      constructor
      · intro hx; rw [hI] at hx; exact hx
      · intro hx; rw [hI]; exact hx
    have hgen : ∀ a ∈ L.comapSet I, ∀ d, coeff d (p.τ (L.incl a)) ∈ M := by
      intro a ha d
      have hd : Finsupp.equivMapDomain (finCongr h) (Finsupp.equivMapDomain (finCongr h).symm d) = d := by
        rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]
      rw [← hIM, ← hd, ← hc a]
      exact hK a ha _
    intro f hf d
    rw [hIM] at hf ⊢
    revert d
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact hgen a ha
    | zero => intro d; rw [map_zero, map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact M.add_mem (hx d) (hy d)
    | smul r x _ hx =>
      intro d
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
      refine M.sum_mem fun q _ => ?_
      have h1 : coeff q.1 (p.τ (r : K)) ∈ R := hEq _ r.2 q.1
      have h2 := M.smul_mem (⟨_, h1⟩ : R) (hx q.2)
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      exact h2

end Desingularization.SemistableReduction.LevelSubrings
