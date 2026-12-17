import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChartFace
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def faceComplementIdeal (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField)
    (F' : Set (L.E × (Fin r → ℤ))) : Ideal (logChartAlgebra L t e z) :=
  Ideal.span {x | ∃ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ F', (x : L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}

noncomputable def twistedNorm (L : DiscreteSubfieldOver g B) {r : ℕ} (τ : Fin r → g.Ebˣ) (q : L.E × (Fin r → ℤ)) : ℝ≥0 :=
  g.vE ((q.1 : g.Eb) * ((∏ i, τ i ^ q.2 i : g.Ebˣ) : g.Eb))
end

def FaceQuotientIsNormalDomain : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField), (m = 0 → r = 0) →
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField) →
    ∀ F', IsFace L.toDiscreteSubfieldOver t F' →
      IsDomain (logChartAlgebra L t e z ⧸ faceComplementIdeal L t e z F') ∧ IsIntegrallyClosed (logChartAlgebra L t e z ⧸ faceComplementIdeal L t e z F')

def FaceCutOutByPoint : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B) (r m : ℕ) (t : Fin m → Fin r → g.Ebˣ), (m = 0 → r = 0) →
    ∀ F', IsFace L t F' → F' = polytopeMonoidNonzero L t ∨
      ∃ τ : Fin r → g.Ebˣ, (∀ q ∈ polytopeMonoid L t, twistedNorm L τ q ≤ 1) ∧ ∀ q ∈ polytopeMonoidNonzero L t, (q ∈ F' ↔ twistedNorm L τ q = 1)

end Desingularization.SemistableReduction.LevelIdeals
