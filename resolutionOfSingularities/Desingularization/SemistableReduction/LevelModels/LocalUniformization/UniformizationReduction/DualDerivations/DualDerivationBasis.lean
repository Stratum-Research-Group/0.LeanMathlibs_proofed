import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace StandardEtaleChart
variable {K : IntermediateField k Ω} (C : ValuationChartsAndHenselization.ValuationChart w K)

def dualDerivationComplementCoord : C.CoordinateIndex → Ω := Sum.elim (fun _ => -C.x0) (fun _ => 0)

noncomputable def coordSubalgebra : Subalgebra (groundValuationRing k w) Ω := Algebra.adjoin (groundValuationRing k w) (insert C.x0 (Set.range C.coord))

def IsStandardEtalePresentation (θ : Ω) (G : Polynomial Ω) : Prop :=
  G.Monic ∧ (∀ n, G.coeff n ∈ StandardEtaleChart.coordSubalgebra C) ∧ G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧
    (C.R : Set Ω) = localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))))

end StandardEtaleChart

variable (k Ω w)

def ExistsUniqueSpanningDualDerivationBasis : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChartsAndHenselization.ValuationChart w K), (∃ d, C.IsDualDerivationBasis d) ∧
    ∀ d, C.IsDualDerivationBasis d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = StandardEtaleChart.dualDerivationComplementCoord C i) ∧ (∀ i (f : K), d i f ∈ K) ∧
      (∀ d', C.IsDualDerivationBasis d' → d' = d) ∧
      ∀ (D : Derivation k K Ω) (τ : C.CoordinateIndex → K), (∀ i, (τ i : Ω) = C.coord i) →
        ∀ f, D f = ∑ i, D (τ i) / C.logScale i * d i f

def DualDerivationMapsRingOfStandardEtale : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChartsAndHenselization.ValuationChart w K) (θ : Ω) (G : Polynomial Ω), StandardEtaleChart.IsStandardEtalePresentation C θ G →
    ∀ d, C.IsDualDerivationBasis d → (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧
      (∀ i (f : K), (f : Ω) = C.x0 → d i f = StandardEtaleChart.dualDerivationComplementCoord C i)

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
