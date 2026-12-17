import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}

def PushedBallLemmaOfMemAt (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → AutomorphismFamily κg K a)
    (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop := ∀ (X : ChartTower p K a FF ℓA) (Y : PushedValuation X) (m : ℕ) (b : Fin m → Ω)
  (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange)
  (hR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ X.C₁.R → Qb f ∈ R₁.R)
  (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
  (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange), R₁.IsDualDerivations d →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Qb f) →
  (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f) →
  (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧ (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
  (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f → R₁.IsMonomial (Qb f)) → R₁.IsMonomial Y.u → (∀ i, R₁.IsMonomial (b i)) →
  Y.u ∈ R₁.R → (∀ i, b i ∈ R₁.R) →
  ∀ (J : R₁.R), (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) →
  ∀ (P : R₁.R →ₐ[k] Ω), IsCentredPoint R₁.R R₁.x P →
  ∀ (π : X.C₁.R →ₐ[k] Ω) (ζ : Fin (m + 1) → Ω) (δ : ℝ≥0),
    (∃ θu : ℝ, θu < 1 ∧ ∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g → ‖π f - P g'‖ ≤ θu) →
    (∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : adjoinTuple (adjoinTuple K ![Y.u]) b) (G G' : R₁.R), (f : Ω) = X.C₁.coords i → (n : Ω) = X.C₁.logNormalizer i →
      (g : Ω) = f → (g' : Ω) = n → (G : Ω) = Qb g → (G' : Ω) = Qb g' → ‖π f - P G‖₊ ≤ δ * ‖P G'‖₊) →
    (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → ‖ζ j - P G‖₊ ≤ δ * ‖P G‖₊) →
    δ < ‖P J‖₊ ^ 2 →
    ∃ P' : R₁.R →ₐ[k] Ω, (∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) b) (g' : R₁.R), (g : Ω) = f → (g' : Ω) = Qb g →
        P' g' = π f) ∧ (∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j → P' G = ζ j) ∧
      (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖P' f - P f‖ ≤ θu) ∧ ∀ i (f n : R₁.R), (f : Ω) = R₁.coords i → (n : Ω) = R₁.logNormalizer i →
        ‖P' f - P f‖₊ * ‖P J‖₊ ≤ δ * ‖P n‖₊

def PushedBallLemmaOfMem : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1),
  PushedBallLemmaOfMemAt p K a FF ℓA

end Desingularization.LogResolution.PushedBall
