import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MatchedRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFormUniqueness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.withUniformizer {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (L' : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (h : L.E = L'.E) :
    Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K :=
  { L with
    ϖ := L'.ϖ
    mem := h ▸ L'.mem
    ne := L'.ne
    lt := L'.lt
    unif := by rw [h]; exact L'.unif }

theorem exists_matchedLevelForm {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelsEventuallyMatched g := by
  intro A ξ c D L₁
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := A.F.var
  have hξ := D.res.mem
  rw [hX] at hξ
  obtain ⟨A₀, hA₀, p, hp, hξp⟩ := Set.mem_iUnion₂.1 hξ
  subst hξp
  obtain ⟨L₁', h11, hQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField kk g A.K D.K' L₁ A₀ p (hs A₀ hA₀).1 hp D.ρ D.res.res.1
  obtain ⟨LT₁, hE₁, -, hr₁⟩ := hQ L₁' le_rfl
  refine ⟨LT₁, fun LT hLevelGe => ?_⟩
  have hEle : L₁'.E ≤ LT.toDiscretelyValuedSubfield.E := hE₁ ▸ hLevelGe.1
  obtain ⟨L'', hE'', hle''⟩ := L₁'.exists_le_subfield_eq LT.toDiscretelyValuedSubfield hEle
  have hle : L₁' ≤ L''.withUniformizer LT.toDiscretelyValuedSubfield hE'' := hle''
  obtain ⟨LT', hE', -, hr'⟩ := hQ (L''.withUniformizer LT.toDiscretelyValuedSubfield hE'') hle
  have hEE : LT'.E = LT.E := hE'.trans hE''
  refine ⟨L''.withUniformizer LT.toDiscretelyValuedSubfield hE'', le_trans h11 hle, hE''.symm, rfl, fun z => ?_⟩
  rw [← hr' z]
  have h1 : LT₁ ≤ LT' := by
    refine ⟨?_, ?_⟩
    · show LT₁.E ≤ LT'.E
      rw [hEE]; exact hLevelGe.1
    · rintro x ⟨x₀, rfl⟩
      obtain ⟨y, hy⟩ := (hr₁ (LT₁.incl x₀)).1 ⟨x₀, rfl⟩
      obtain ⟨y', hy'⟩ := hle.2 (⟨y.1, rfl⟩ : L₁'.incl y.1 ∈ L₁'.incl.fieldRange)
      have hm : y' ∈ (L''.withUniformizer LT.toDiscretelyValuedSubfield hE'').comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ p) := by
        show (L''.withUniformizer LT.toDiscretelyValuedSubfield hE'').incl y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ p
        rw [hy']; exact y.2
      obtain ⟨w, hw⟩ := (hr' (LT₁.incl x₀)).2 ⟨⟨y', hm⟩, by
        rw [← hy]; congr 1; exact Subtype.ext hy'⟩
      exact ⟨w, hw⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_unique kk g D.K' LT₁ LT hLevelGe z, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_unique kk g D.K' LT₁ LT' h1 z, hEE]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
