import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
def ExistsPushedBaseCoordinates : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n),
    StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1} (X : ChartTower p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuationWithFamilies X),
  ∃ (hK₀ : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (T₀ : Fin (j + 1) → Ω),
    (∀ i (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Ω) = T i → T₀ (Fin.castAdd 1 i) = Y.Q f) ∧ T₀ (Fin.natAdd j 0) = Y.u ∧
    adjoinTuple (Y.Q.comp (inclusion hK₀)).fieldRange T₀ = Y.Q.fieldRange ∧
    IsSmallFiniteTypeOverGround Y.pushedGround (Y.Q.comp (inclusion hK₀)).fieldRange ∧
    AlgebraicIndependent (Y.Q.comp (inclusion hK₀)).fieldRange T₀ ∧ HasLocalMonomializationAtThick Y.pushedGround (normValuation Ω) (Y.Q.comp (inclusion hK₀)).fieldRange ∧
    IsValuedFunctionFieldOverGround Y.pushedGround Y.Q.fieldRange ∧ HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange ∧
    ∀ i : Fin j, ∃ (t : Fin n) (l : Fin N), (∀ f ∈ (Y.Q.comp (inclusion hK₀)).fieldRange, (Y.FF₁ t).g f = f) ∧
      ∀ i', (Y.FF₁ t).g (T₀ i') = if i' = Fin.castAdd 1 i then T₀ i' * (1 + a l) else T₀ i'
def ExistsTorusOfPushedParameter : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}, IsSmallFiniteTypeOverGround κg K → 0 < N →
  ∀ {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
  ∃ (Φ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) (l : Fin N), Φ.HasGroupLaw ∧
    (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange, Φ.g f = f) ∧ Φ.g Y.u = Y.u * (1 + a l)
def ExistsTransportedFormalFlow : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
    {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (A : FormalFlow K),
    A.IsAffineOver κg → HasLocalMonomialization Y.pushedGround (normValuation Ω) Y.Q.fieldRange → (A.Sg : Set Ω) ⊆ X.C₁.R → (A.lawc : Ω) ∈ X.C₂.R → ∀ γ : ℝ≥0, 1 < γ →
    (A.radius < A.cap → ∃ (f : K) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Ω)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
      X.C₂.IsMonomial (f : Ω) ∧ X.C₂.IsMonomial (A.coeff e f)) →
  ∃ A₁ : FormalFlow Y.Q.fieldRange, A₁.IsAffineOver Y.pushedGround ∧ A₁.cap = A.cap ∧ 0 < A₁.radius ∧ A₁.radius < A.radius * γ ∧
    (∀ (f₀ : K) (f g : adjoinTuple K ![Y.u]) (f' : Y.Q.fieldRange) (e : ℕ), (f : Ω) = f₀ → (g : Ω) = A.coeff e f₀ →
      (f' : Ω) = Y.Q f → A₁.coeff e f' = Y.Q g) ∧
    (A₁.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple K ![Y.u] => Y.Q f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k {Y.u}) ∧
    ∀ f' : Y.Q.fieldRange, (f' : Ω) = Y.u → A₁.τ f' = PowerSeries.C f'
end Desingularization.LogResolution.PushedBall.PushedRefinement
