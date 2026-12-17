import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def polytopeMonoid (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) : Set (L.E × (Fin r → ℤ)) :=
  {q | (((q.1 : L.E) : g.Eb), q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t}

noncomputable abbrev logChartAlgebra (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) :
    Subalgebra L.valuation.integer L.FormField :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField)

def IsLogChartWith (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ)
    (z : Fin s → L.FormField) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (m = 0 → r = 0) ∧ (∃ h : logChartAlgebra L t e z ≤ A', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (logChartAlgebra L t e z) A' h) ∧
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField)

def IsLogChart (L : FunctionFieldFormOver g B K) (A' : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∃ (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField), IsLogChartWith L A' t e z

def IsLogChartPoint (L : FunctionFieldFormOver g B K) (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (S : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∃ A', IsLogChart L A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ X'

def IsInClosedFiber (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : Prop := L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S

noncomputable abbrev monomialsAtPoint (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : Set L.FormField := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal S

abbrev IsMonomialAt (L : FunctionFieldFormOver g B K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (S : Subalgebra L.valuation.integer L.FormField) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal L.uniformizerIdeal J S

def ContainsUniformizerPow (L : FunctionFieldFormOver g B K) (X' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  ∃ n : ℕ, ∀ S ∈ X', L.uniformizerForm ^ n ∈ J S
end

def LogChartAlgebraIntegrallyClosed : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField), (m = 0 → r = 0) →
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField) → IsIntegrallyClosed (logChartAlgebra L t e z)

def LogChartMonomialsUnitTimesTerm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', ∀ x ∈ monomialsAtPoint L S,
      ∃ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, q.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)

def CloseUpMonomialAtLogChartPoints : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (X' V' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V' X' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V' J →
    ∀ S ∈ X', IsLogChartPoint L X' S → (∀ S₁ ∈ V', S ≤ S₁ → IsMonomialAt L J S₁) → IsMonomialAt L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J) S

end Desingularization.SemistableReduction.LevelIdeals
