import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsSeriesOverForm (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ Set.range L.incl

def IsMoveOverForm (L : FunctionFieldForm g K) {σ : Type} (τ : K → MvPowerSeries σ K) : Prop := ∀ y : L.FormField, IsSeriesOverForm L (τ (L.incl y))

def IsPresentationOverForm (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) : Prop := IsMoveOverForm L p.τ ∧ p.T ∈ Set.range L.incl

def IsCarrierDefinedOverForm (L : FunctionFieldForm g K) {σ : Type} (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) : Prop :=
  B = Algebra.adjoin g.vE.integer {b | b ∈ B ∧ IsSeriesOverForm L b}

def IsRestrictedPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField) : Prop :=
  ∃ h : p'.N = p.N, L.incl p'.T = p.T ∧ (∀ i, p'.ε i = p.ε (Fin.cast h i)) ∧
    ∀ (y : L.FormField) (d : Fin p'.N →₀ ℕ),
      L.incl (coeff d (p'.τ y)) = coeff (Finsupp.equivMapDomain (finCongr h) d) (p.τ (L.incl y))
end

def PresentationOverFormMonotone : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K), IsPresentationOverForm L p →
    (∀ L' : FunctionFieldForm g K, L ≤ L' → IsPresentationOverForm L' p) ∧ ∃ p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField, IsRestrictedPresentation L p p'

def EtaleCarrierEventuallyDefinedOverForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (N : ℕ) (B : Subalgebra g.vE.integer (MvPowerSeries (Fin N) K))
    (s : MvPolynomial (Fin N) A →+* B), A.FG → (∀ b ∈ B, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) b) →
    (∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin N) K) = X i) →
    (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin N) K) = C (a : K)) → s.Etale →
    ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → IsCarrierDefinedOverForm L B

def NonunitNormBoundOverForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), A.FG → p.IsPrime → IsChartDefinedOverForm L A →
    ∀ w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K, w.HasCenter (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) →
    ∃ c : ℝ, c < 1 ∧ ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), w.v (L.incl x) ≤ c

end Desingularization.SemistableReduction.LevelIdeals
