import Desingularization.SemistableReduction.StableCharts.PushedEmbeddings
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsJacobianDerivations (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → IsometricFamily K a)
    (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop :=
  ∀ (X : ChartTowerData p K a FF ℓA) (Y : PushedEmbedding X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0),
  (∀ i, 0 < r i ∧ r i < 1) → IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r →
  ∀ (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω), (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) →
  (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) →
  IsFullValuation (normValuation Ω) K →
  ∃ θ₀ : ℝ≥0, θ₀ < 1 ∧ ∀ C'' : MonomialChart (normValuation Ω) K, X.C₁.IsDominatedBy C'' → θ₀ < C''.infLogJacobianValuation →
    ∃ D : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Derivation k Qb.fieldRange Ω,
      (∀ i (f : Qb.fieldRange), ‖D i f‖₊ * C''.infLogJacobianValuation ^ 2 ≤ ‖(f : Ω)‖₊) ∧
      ∀ τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange,
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coordinates i → (τ (Sum.inl i) : Ω) = Qb f) →
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f) →
      (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
        (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
      X.C₁.infLogJacobianValuation ≤ ‖Matrix.det (Matrix.of fun i j => D i (τ j) / (ν j : Ω))‖₊
end

def ExistsJacobianDerivationsHahn : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1),
  ExistsJacobianDerivations p K a FF ℓA

end Desingularization.SemistableReduction.FormalFlows
