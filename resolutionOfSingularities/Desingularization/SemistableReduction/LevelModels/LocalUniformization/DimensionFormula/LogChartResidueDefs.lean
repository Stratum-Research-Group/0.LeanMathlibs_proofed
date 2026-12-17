import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

def LogChartMaximalIdealSpan {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (A : Subalgebra vk.integer K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
  (W : Fin d → K) (a₀ : k × (Fin r → ℤ)), IsLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (s : ℕ) (g : Fin s → k × (Fin r → ℤ)), (∀ l, IsUnitIn (localizationAt A p) (monomialTerm e (g l))) →
  (∀ q ∈ Q, IsUnitIn (localizationAt A p) (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2) →
  nonunitsIn (localizationAt A p) = span (localizationAt A p)
    ({f | ∃ q ∈ Q, ¬ IsUnitIn (localizationAt A p) (monomialTerm e q) ∧ f = monomialTerm e q} ∪
     {x | x ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) ∧
       x ∈ nonunitsIn (localizationAt A p)})

def LogChartResidueSeparable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (A : Subalgebra vk.integer K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
  (W : Fin d → K) (a₀ : k × (Fin r → ℤ)), IsLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (s : ℕ) (g : Fin s → k × (Fin r → ℤ)), (∀ l, IsUnitIn (localizationAt A p) (monomialTerm e (g l))) →
  (∀ q ∈ Q, IsUnitIn (localizationAt A p) (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2) →
  ∀ (d' : ℕ) (W' : Fin d' → K),
  (∀ j, W' j ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W)) →
  (∀ P : MvPolynomial (Fin d') k, IsPrimitive vk P → MvPolynomial.aeval W' P ∉ nonunitsIn (localizationAt A p)) →
  (∀ x ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W),
    ∃ P : MvPolynomial (Option (Fin d')) k, (∀ n, vk (P.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o x W') P ∈ nonunitsIn (localizationAt A p) ∧
      MvPolynomial.aeval (fun o => Option.elim o x W') (MvPolynomial.pderiv none P) ∉ nonunitsIn (localizationAt A p)) →
  ∀ f ∈ localizationAt A p, ∃ P : MvPolynomial (Option (Fin d')) k, (∀ n, vk (P.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f W') P ∈ nonunitsIn (localizationAt A p) ∧
    IsUnitIn (localizationAt A p) (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none P))

def ExistsJacobianParametersAtPrime (k : Type u) [Field k] : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
  (q : Ideal (MvPolynomial σ k)), q.IsPrime →
  ∃ (c' d' : ℕ) (y'' : Fin c' → MvPolynomial σ k) (W'' : Fin d' → MvPolynomial σ k) (h : σ ≃ (Fin c' ⊕ Fin d')),
    (∀ j, y'' j ∈ q) ∧ (∀ f ∈ q, ∃ t ∉ q, t * f ∈ Ideal.span (Set.range y'')) ∧
    (∀ P : MvPolynomial (Fin d') k, P ≠ 0 → MvPolynomial.aeval W'' P ∉ q) ∧
    (∀ G : MvPolynomial σ k, ∃ P : MvPolynomial (Option (Fin d')) k,
      MvPolynomial.aeval (fun o => Option.elim o G W'') P ∈ q ∧
      MvPolynomial.aeval (fun o => Option.elim o G W'') (MvPolynomial.pderiv none P) ∉ q) ∧
    Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') =>
      MvPolynomial.pderiv (h.symm l) (Sum.elim y'' W'' i)) ∉ q

def LogChartTrdegEq {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K)
  (A : Subalgebra vk.integer K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K)
  (W : Fin d → K) (a₀ : k × (Fin r → ℤ)), IsLogChart π A e Q y W a₀ → Algebra.trdeg k K = (r + c + d : ℕ)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
