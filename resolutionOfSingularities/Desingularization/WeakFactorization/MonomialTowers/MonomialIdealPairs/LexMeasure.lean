import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.ExceptionalExponents
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {α : Type*}

noncomputable def lexMeasure (B : Set α) (f : α → ℕ) : ℕ ×ₗ ℕ :=
  toLex (sSup (f '' B), (B ∩ {p | f p = sSup (f '' B)}).ncard)

theorem sSup_image_eq_of_max {B : Set α} (hB : B.Finite) {f : α → ℕ} {p0 : α} (hp0 : p0 ∈ B)
    (hmax : ∀ p ∈ B, f p ≤ f p0) : sSup (f '' B) = f p0 := by
  refine IsGreatest.csSup_eq ⟨⟨p0, hp0, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hmax p hp

theorem lexMeasure_lt {B B' : Set α} (hB : B.Finite) (hB' : B'.Finite) {f f' : α → ℕ} {p0 : α} (hp0 : p0 ∈ B)
    (hmax : ∀ p ∈ B, f p ≤ f p0)
    (h : ∀ p ∈ B', (p ∈ B ∧ p ≠ p0 ∧ f' p = f p) ∨ f' p < f p0) : lexMeasure B' f' < lexMeasure B f := by
  have hM : sSup (f '' B) = f p0 := sSup_image_eq_of_max hB hp0 hmax
  
  have hle : ∀ p ∈ B', f' p ≤ f p0 := by
    intro p hp
    rcases h p hp with ⟨hpB, -, hfp⟩ | hlt
    · exact hfp ▸ hmax p hpB
    · exact hlt.le
  have hM' : sSup (f' '' B') ≤ f p0 := by
    apply csSup_le'
    rintro _ ⟨p, hp, rfl⟩
    exact hle p hp
  unfold lexMeasure
  rw [Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  rw [hM]
  rcases hM'.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [heq]
    
    apply Set.ncard_lt_ncard _ (hB.subset Set.inter_subset_left)
    refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro p ⟨hp, hfp⟩
      rcases h p hp with ⟨hpB, -, hfp'⟩ | hlt
      · exact ⟨hpB, by simpa [hfp'] using hfp⟩
      · exact absurd (show f' p = f p0 from hfp) hlt.ne
    · intro hEq
      have : p0 ∈ B' ∩ {p | f' p = f p0} := hEq ▸ ⟨hp0, rfl⟩
      rcases h p0 this.1 with ⟨-, hne, -⟩ | hlt
      · exact hne rfl
      · exact hlt.ne this.2

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
