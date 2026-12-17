import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ArchimedeanDomination
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.ArchimedeanDominationOfForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Mathlib
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isArchimedeanSubalgebra_dominates_of_isVertical (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) {p : Ideal A} (hp : p.IsPrime) (hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) {O : Subalgebra g.vE.integer K}
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (S : Finset K)
    (hS : ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O) :
    ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ S, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
  classical
  obtain ⟨L, hch, hL⟩ := HeightOneLocalization.exists_isChartDefinedOverForm_of_finset A hA S
  have hpre : ∀ x : K, ∃ y : L.FormField, x ∈ S → L.incl y = x := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y, hy⟩ := hL x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose pre hpre using hpre
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_isArchimedeanSubalgebra_dominates_of_isVertical_of_form hRF L hA hch hp hV hO hdom (S.image pre) (by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    rw [hpre s hs]
    exact hS s hs)
  refine ⟨W, h1, h2, h3, h4, fun z hz => ?_⟩
  have h := h5 (pre z) (Finset.mem_image_of_mem _ hz)
  rwa [hpre z hz] at h
end

theorem dominatedByRankOneValuation_of_normalizationIsFG {kk : Type u} [Field kk] (g : RankOneBase kk) (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation g.vE := by
  classical
  intro K _ _ R O S hR hne hO hdom hSf hS
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have key : ∃ W : Subalgebra g.vE.integer K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ W ≠ ⊤ ∧ IsArchimedeanSubalgebra W ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ∧ ∀ z ∈ hSf.toFinset, z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn W := by
    by_cases hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    · exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_isArchimedeanSubalgebra_dominates_of_isVertical hRF hA hp hV hO hdom _ fun z hz => hS (hSf.mem_toFinset.1 hz)
    · exact exists_isArchimedeanSubalgebra_dominates_of_not_isVertical hA hp hV hne hO hdom _ fun z hz => hS (hSf.mem_toFinset.1 hz)
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := key
  exact ⟨W, h1, ⟨h1, h2, fun O' _ hle => h3.eq_or_eq_top_of_le O' hle⟩, h4, fun z hz => h5 z (hSf.mem_toFinset.2 hz)⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
