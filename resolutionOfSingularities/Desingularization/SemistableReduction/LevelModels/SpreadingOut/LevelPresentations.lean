import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def SeriesIsOfLevel (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ Set.range L.incl

def MoveIsOfLevel (L : FunctionFieldForm g K) {σ : Type} (τ : K → MvPowerSeries σ K) : Prop := ∀ y : L.formField, SeriesIsOfLevel L (τ (L.incl y))

def PresentationIsOfLevel (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) : Prop := MoveIsOfLevel L p.τ ∧ p.T ∈ Set.range L.incl

def CarrierIsOfLevel (L : FunctionFieldForm g K) {σ : Type} (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) : Prop :=
  B = Algebra.adjoin g.vE.integer {b | b ∈ B ∧ SeriesIsOfLevel L b}

def IsLevelFormPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField) : Prop :=
  ∃ h : p'.N = p.N, L.incl p'.T = p.T ∧ (∀ i, p'.ε i = p.ε (Fin.cast h i)) ∧
    ∀ (y : L.formField) (d : Fin p'.N →₀ ℕ),
      L.incl (coeff d (p'.τ y)) = coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ (L.incl y))
end

def PresentationLevelMonotoneAndHasLevelForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K), PresentationIsOfLevel L p →
    (∀ L' : FunctionFieldForm g K, L ≤ L' → PresentationIsOfLevel L' p) ∧ ∃ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField, IsLevelFormPresentation L p p'

def PresentationEquivIffLevelForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField) (R : Subalgebra g.vE.integer K),
    IsLevelFormPresentation L p p' → (IsChartDefinedOver L R ∨ (IsVertical g R ∧ IsPointDefinedOver L R)) → (p.PreservesSubalgebra R ↔ p'.IsDefinedOver (L.comapSubalgebra R))

def NonunitValuationBoundedAtLevel : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime → IsChartDefinedOver L A →
    ∀ w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K, w.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) →
    ∃ c : ℝ, c < 1 ∧ ∀ x ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), w.v (L.incl x) ≤ c

end Desingularization.SemistableReduction.LevelSubrings
