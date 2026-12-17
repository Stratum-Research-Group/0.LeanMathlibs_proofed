import Foliation.Compat.Monomialization.MonomialCharts
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Foliation.Compat.Monomialization
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
def ChartDescendsAlongHenselRoot : Prop :=
  ∀ (K : IntermediateField k Ω) (A : Subalgebra k Ω) (G : Polynomial Ω) (θ₀ θ : Ω), Desingularization.SemistableReduction.LocalMonomialization.IsAffineModel w K A →
    Desingularization.SemistableReduction.LocalMonomialization.IsHenselianRoot w A G θ₀ θ → G = (minpoly K θ).map (algebraMap K Ω) →
    ∀ C' : Desingularization.SemistableReduction.LocalMonomialization.MonomialChart w (K ⊔ k⟮θ⟯), C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ}) → C'.IsMultipleOfFullMonomial (G.eval θ₀) →
    ∃ C : Desingularization.SemistableReduction.LocalMonomialization.MonomialChart w K, C.HasMonomialDenominatorsOver A ∧ (∀ f ∈ K, (f ∈ C.R ↔ f ∈ C'.R) ∧ (C.IsMonomial f ↔ C'.IsMonomial f) ∧
      (C.IsMultipleOfFullMonomial f ↔ C'.IsMultipleOfFullMonomial f))
end Foliation.Compat.Monomialization
