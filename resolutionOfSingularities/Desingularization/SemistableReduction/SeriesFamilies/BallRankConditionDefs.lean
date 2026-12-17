import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallRankConditions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsLiftedWitness (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) (T n u : K') : Prop :=
  (∃ n₁ ∈ Desingularization.LogRegularModels.monomials π y, ∃ u₁ ∈ y, n = i n₁ ∧ u = i u₁) ∨ (n = T ∧ u = 1)
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def RankConditionAtBallPoint : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → A.CodimLE (m + 1) → ∀ y ∈ V, CodimLEAt A.c y (m + 1)

def RankConditionTransportToCube : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → ∀ y ∈ V, ∀ z ∈ C.X, Desingularization.LogRegularModels.Dominates z (y.map i) → CodimLEAt A.c y (m + 1) →
  T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → B.K), Algebra.trdeg k B.K ≤ (ρ + (m + 1) : ℕ) ∧
    (∀ a, n a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧ n' a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧ u a ∈ z ∧ u' a ∈ z ∧
      HasUnitCoeff z ((composeList l).τ (u a)) ∧ HasUnitCoeff z ((composeList l).τ (u' a))) ∧
    RatiosAlgIndependentAt z (fun a => MvPowerSeries.C (n a)⁻¹ * (composeList l).τ (n a * u a)) (fun a => MvPowerSeries.C (n' a)⁻¹ * (composeList l).τ (n' a * u' a)) ∧
    ∀ a, IsLiftedWitness i A.uniformizerIdeal y T (n a) (u a) ∧ IsLiftedWitness i A.uniformizerIdeal y T (n' a) (u' a)

def BallPresentationCoeffSmall : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) c J',
  IsBallLocalization A B i T N s V C c J' → ∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p →
  ∀ n₁ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, ∀ u₁ ∈ y, ∀ d, d ≠ 0 → ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a

def BallAddsIndependentPair : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) c J' (c' : PresentationChain C C.X) (mb : PresentationFamily C.X)
    (E : Desingularization.LogRegularModels.IdealSheaf k B.K) (l : List (LocalPresentation k B.K)) (p : LocalPresentation k B.K),
  IsBallLocalization A B i T N s V C c J' → c'.M = c.M ++ [mb] → (∀ z ∈ C.X, ∀ p ∈ mb.presentationsAt z, IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p) →
  B.F.IsAdmissibleIdeal B.space E → (∀ z ∈ C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space E) z) →
  ∀ u ∈ C.tube C.X, ∀ z ∈ C.X, u.HasCenter z → ¬ Desingularization.LogRegularModels.IsUnitIn z T → c.IsPresentationWordAt z l → p ∈ mb.presentationsAt z →
  ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ f ∈ y, (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') →
  ∀ p₀, IsBallPresentation i A.uniformizerIdeal y ![T] T p₀ → ∀ d, d ≠ 0 → u.v (coeff d (p₀.τ (i f))) = B.idealNorm E u →
  ∃ n₀ u₀ n₀' u₀' : B.K, n₀ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧ n₀' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧ u₀ ∈ z ∧ u₀' ∈ z ∧
    HasUnitCoeff z (compExpand (composeList l).τ p.τ u₀) ∧ HasUnitCoeff z (compExpand (composeList l).τ p.τ u₀') ∧
    let F₀ := MvPowerSeries.C n₀⁻¹ * compExpand (composeList l).τ p.τ (n₀ * u₀)
    let G₀ := MvPowerSeries.C n₀'⁻¹ * compExpand (composeList l).τ p.τ (n₀' * u₀')
    HasCoeffsIn z F₀ ∧ HasCoeffsIn z G₀ ∧ HasUnitCoeff z (constantPartInAddedVars G₀) ∧ HasUnitCoeff z (F₀ * constantPartInAddedVars G₀ - G₀ * constantPartInAddedVars F₀)

end Desingularization.SemistableReduction.BallFamilies.BallRankConditions
