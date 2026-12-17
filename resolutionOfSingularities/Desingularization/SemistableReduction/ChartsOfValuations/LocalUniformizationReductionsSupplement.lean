import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.Statements

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def HenselizationEqOfStandardPresentation : Prop :=
  ∀ (K : IntermediateField k Ω) (ι : Type) [Fintype ι] (z : ι → Ω) (s : ℕ) (W : Fin s → Ω) (θ : Ω)
    (G : (MvPolynomial (ι ⊕ Fin s) k)[X]), (∀ i, w (z i) < 1) → AlgebraicIndependentResidues k w W → G.Monic →
    (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom).eval θ = 0 →
    w ((derivative (G.map (MvPolynomial.aeval (Sum.elim z W)).toRingHom)).eval θ) = 1 →
    K = IntermediateField.adjoin k (insert θ (Set.range (Sum.elim z W))) →
    ∃ θ₀ : Ω, (G.map (MvPolynomial.aeval (Sum.elim (fun _ => 0) W)).toRingHom).eval θ₀ = 0 ∧
      w (θ - θ₀) < 1 ∧
      henselization w K = henselization w (IntermediateField.adjoin k (insert θ₀ (Set.range (Sum.elim z W))))

end Desingularization.SemistableReduction.Charts

