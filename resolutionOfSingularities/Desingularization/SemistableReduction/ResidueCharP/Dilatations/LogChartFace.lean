import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def polytopeMonoidNonzero (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) : Set (L.E × (Fin r → ℤ)) := {q | q ∈ polytopeMonoid L t ∧ q.1 ≠ 0}

def IsFace (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (F : Set (L.E × (Fin r → ℤ))) : Prop :=
  F ⊆ polytopeMonoidNonzero L t ∧ ((1 : L.E), (0 : Fin r → ℤ)) ∈ F ∧
    ∀ q ∈ polytopeMonoidNonzero L t, ∀ q' ∈ polytopeMonoidNonzero L t, ((q.1 * q'.1, q.2 + q'.2) ∈ F ↔ q ∈ F ∧ q' ∈ F)

def unitFace (L : FunctionFieldFormOver g B K) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (S : Subalgebra L.valuation.integer L.FormField) :
    Set (L.E × (Fin r → ℤ)) := {q | q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)}

noncomputable def monomialIdeal (L : FunctionFieldFormOver g B K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (𝔞 : Set (L.E × (Fin r → ℤ))) (S : Subalgebra L.valuation.integer L.FormField) : Set L.FormField :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ q ∈ 𝔞, x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}
end

def LogChartFaceIdealPrime : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', ∀ F', IsFace L.toDiscreteSubfieldOver t F' → unitFace L t e S ⊆ F' →
      (1 : L.FormField) ∉ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F') S ∧
      ∀ x ∈ S, ∀ y ∈ S, x * y ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F') S →
        x ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F') S ∨ y ∈ monomialIdeal L e (polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F') S

def LogChartMonomialContraction : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', ∀ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', S ≤ S' → ∀ 𝔞 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t,
      (∀ q ∈ 𝔞, ∀ q' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (q.1 * q'.1, q.2 + q'.2) ∈ 𝔞) →
      (S : Set L.FormField) ∩ monomialIdeal L e 𝔞 S' =
        monomialIdeal L e {q | q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t ∧ ∃ u ∈ unitFace L t e S', (q.1 * u.1, q.2 + u.2) ∈ 𝔞} S

end Desingularization.SemistableReduction.LevelIdeals
