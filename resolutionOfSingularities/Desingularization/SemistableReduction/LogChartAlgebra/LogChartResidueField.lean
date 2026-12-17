import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

def LogChartMaximalIdealSpan (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsEtaleLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (s : ℕ) (g : Fin s → Fin r → ℤ), (∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e (g l))) →
  (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l) →
  Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p)
    ({f | ∃ a ∈ Q, ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) ∧ f = laurentMonomial e a} ∪
     {x | x ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) ∧
       x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p)})

def LogChartResidueFieldSeparable (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsEtaleLogChart π A e Q y W a₀ → ∀ (p : Ideal A), p.IsPrime →
  ∀ (s : ℕ) (g : Fin s → Fin r → ℤ), (∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e (g l))) →
  (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l) →
  ∀ (d' : ℕ) (W' : Fin d' → K),
  (∀ j, W' j ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W)) →
  (∀ P : MvPolynomial (Fin d') k, P ≠ 0 → MvPolynomial.aeval W' P ∉ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p)) →
  (∀ x ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W),
    ∃ P : MvPolynomial (Option (Fin d')) k,
      MvPolynomial.aeval (fun o => Option.elim o x W') P ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) ∧
      MvPolynomial.aeval (fun o => Option.elim o x W') (MvPolynomial.pderiv none P) ∉ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p)) →
  ∀ f ∈ Desingularization.LogRegularModels.localizationAt A p, ∃ P : MvPolynomial (Option (Fin d')) k,
    MvPolynomial.aeval (fun o => Option.elim o f W') P ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) ∧
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (MvPolynomial.aeval (fun o => Option.elim o f W') (MvPolynomial.pderiv none P))

def ExistsJacobianCoordinatesAtPolynomialPrime (k : Type u) [Field k] : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
  (q : Ideal (MvPolynomial σ k)), q.IsPrime →
  ∃ (c' d' : ℕ) (y'' : Fin c' → MvPolynomial σ k) (W'' : Fin d' → MvPolynomial σ k) (h : σ ≃ (Fin c' ⊕ Fin d')),
    (∀ j, y'' j ∈ q) ∧ (∀ f ∈ q, ∃ t ∉ q, t * f ∈ Ideal.span (Set.range y'')) ∧
    (∀ P : MvPolynomial (Fin d') k, P ≠ 0 → MvPolynomial.aeval W'' P ∉ q) ∧
    (∀ G : MvPolynomial σ k, ∃ P : MvPolynomial (Option (Fin d')) k,
      MvPolynomial.aeval (fun o => Option.elim o G W'') P ∈ q ∧
      MvPolynomial.aeval (fun o => Option.elim o G W'') (MvPolynomial.pderiv none P) ∉ q) ∧
    Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') =>
      MvPolynomial.pderiv (h.symm l) (Sum.elim y'' W'' i)) ∉ q

def LogChartTrdegEq (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), IsEtaleLogChart π A e Q y W a₀ → Algebra.trdeg k K = (r + c + d : ℕ)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
