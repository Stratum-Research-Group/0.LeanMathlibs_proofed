import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.GoodLocus
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChartOfStratumDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem formUniformizer_mem_nonUnits_comapSubalgebra_of_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn L R (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hRv L.lt)

theorem baseChangeLocalization_le_of_isVertical (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField) (R' : Subalgebra g.vE.integer K) (hS : ∀ x ∈ S, L.incl x ∈ R')
    (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') (hI : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R') : L.baseChangeLocalization S ≤ R' := by
  obtain ⟨M, hM⟩ := hI
  have hup : L.baseChangeSubalgebra S ≤ R' := Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hup hx
  · obtain ⟨s₀, hs₀, n, c, t, hc, ht, hbe⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S b.2
    have hw : (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) ∈ M := by
      refine Submodule.sum_mem _ fun i _ => ?_
      have h1 : algebraMap g.Eb K (c i) ∈ M := by
        have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R' hV (hc i); rw [← hM] at this; exact this
      have := M.smul_mem (⟨L.incl (t i), hS _ (ht i)⟩ : R') h1
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
    have hsU : Desingularization.LogRegularModels.IsUnitIn S s₀ := by
      by_contra hns
      apply hb
      have h1 : (⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S :=
        Ideal.subset_span (Or.inl ⟨s₀, ⟨hs₀, hns⟩, rfl⟩)
      have h2 : b - ⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ ∈ L.extendedMaximalIdeal S := by
        have : b - ⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ = ∑ i, (⟨algebraMap g.Eb K (c i), L.algebraMap_mem_baseChangeSubalgebra S (hc i).le⟩ :
            L.baseChangeSubalgebra S) * ⟨L.incl (t i), L.embedding_mem_baseChangeSubalgebra S (ht i)⟩ := by
          apply Subtype.ext
          push_cast
          rw [hbe, add_sub_cancel_left]
        rw [this]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨c i, hc i, rfl⟩))
      have := Ideal.add_mem _ h2 h1
      rwa [sub_add_cancel] at this
    have hsU' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (L.incl s₀) :=
      ⟨hS _ hsU.1, (map_ne_zero L.incl).2 hsU.2.1, by rw [← map_inv₀]; exact hS _ hsU.2.2⟩
    have hbR : (b : K) ∈ R' := hup b.2
    have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (b : K) := by
      by_contra hnb
      have h1 : (b : K) ∈ M := by
        have : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := ⟨hbR, hnb⟩
        rw [← hM] at this; exact this
      have h2 : L.incl s₀ ∈ M := by
        have := M.sub_mem h1 hw
        rwa [hbe, add_sub_cancel_right] at this
      have h3 : L.incl s₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := by rw [← hM]; exact h2
      exact h3.2 hsU'
    exact hbU.2.2
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
