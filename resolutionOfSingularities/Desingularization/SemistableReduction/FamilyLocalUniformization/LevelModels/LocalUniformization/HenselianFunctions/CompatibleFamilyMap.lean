import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CompatibleFamilies

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {p : ℕ} {K : IntermediateField k Ω} {N n nA : ℕ}
  {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

def IsPointOfHenselization (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S X.C₂.x π ∧
  (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) ∧
  (∀ i (f' : S), (f' : Ω) = a i → π f' = a i)

def ExistsUniquePoint (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω), (S : Set (Ω)) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) →
  (∃ π, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) ∧ ∀ π π', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π → Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π' → π = π'

def IsCompatibleFamilyMap (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (t : Fin n) (Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω), (S : Set (Ω)) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) → ∀ π, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S X.C₂.x π →
    (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : Ω) = a i → π f' = a i) →
    ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]), (f : Ω) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Ω) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : Ω) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) a →ₐ[k] Ω),
    (∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) →
    ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K) ![Y.u]) a), (f : Ω) ∈ K →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h)

end

section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem isCompatibleFamily_of_isCompatibleFamilyMap {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X} {t : Fin n} {Φ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamilyMap Y t Φ₁)
    (hg : Φ₁.HasGroupLaw) : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsCompatibleFamily Y t Φ₁ := ⟨h.1, h.2.1, h.2.2, hg⟩
end
end CompatibleFamilies
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
