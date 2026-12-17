import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallCodimRankConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsImageWitnessOrCubeVariable (i : K →ₐ[k] K') (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) (T n u : K') : Prop :=
  (∃ n₁ ∈ monomials π y, ∃ u₁ ∈ y, n = i n₁ ∧ u = i u₁) ∨ (n = T ∧ u = 1)
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def CodimRankAtBallPoint : Prop := ∀ (A B : LocalizedFrame vk) i T N s V (C : EquivariantVarietyWithBoundary vk B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → A.CodimLE (m + 1) → ∀ y ∈ V, CodimLEAt A.c y (m + 1)

def RankConditionTransportsToCube : Prop := ∀ (A B : LocalizedFrame vk) i T N s V (C : EquivariantVarietyWithBoundary vk B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → ∀ y ∈ V, ∀ z ∈ C.X, Dominates z (y.map (i.restrictScalars vk.integer)) → CodimLEAt A.c y (m + 1) →
  T ∈ monomials (pullback C.X C.π) z ∧
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → B.K), Algebra.trdeg k B.K ≤ (ρ + (m + 1) : ℕ) ∧
    (∀ a, n a ∈ monomials (pullback C.X C.π) z ∧ n' a ∈ monomials (pullback C.X C.π) z ∧ u a ∈ z ∧ u' a ∈ z ∧
      HasUnitCoeff z ((expansionOfList l).τ (u a)) ∧ HasUnitCoeff z ((expansionOfList l).τ (u' a))) ∧
    ReductionsAlgebraicallyIndependent z (fun a => MvPowerSeries.C (n a)⁻¹ * (expansionOfList l).τ (n a * u a)) (fun a => MvPowerSeries.C (n' a)⁻¹ * (expansionOfList l).τ (n' a * u' a)) ∧
    ∀ a, IsImageWitnessOrCubeVariable i A.boundaryIdeal y T (n a) (u a) ∧ IsImageWitnessOrCubeVariable i A.boundaryIdeal y T (n' a) (u' a)

def BallPresentationCoeffSmall : Prop := ∀ (A B : LocalizedFrame vk) i T N s V (C : EquivariantVarietyWithBoundary vk B.K B.j) c J',
  IsBallLocalization A B i T N s V C c J' → ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p →
  ∀ n₁ ∈ monomials A.boundaryIdeal y, ∀ u₁ ∈ y, ∀ d, d ≠ 0 → ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a

def AppendedPairTranscendenceHypotheses : Prop := ∀ (A B : LocalizedFrame vk) i T N s V (C : EquivariantVarietyWithBoundary vk B.K B.j) c J' (c' : PresentationChain C C.X) (mb : PresentationFamily C.X)
    (E : IdealSheaf vk B.K) (l : List (LocalPresentation vk B.K)) (p : LocalPresentation vk B.K),
  IsBallLocalization A B i T N s V C c J' → c'.M = c.M ++ [mb] → (∀ z ∈ C.X, ∀ p ∈ mb.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) →
  B.F.IsAdmissibleIdeal B.variety E → (∀ z ∈ C.X, IsPrincipalAt (pullback B.variety E) z) →
  ∀ u ∈ C.tube C.X, ∀ z ∈ C.X, u.HasCenter z → ¬ IsUnitIn z T → c.IsPresentationWordAt z l → p ∈ mb.presentationsAt z →
  ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ f ∈ y, (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') →
  ∀ p₀, IsBallPresentation i A.boundaryIdeal y ![T] T p₀ → ∀ d, d ≠ 0 → u.v (coeff d (p₀.τ (i f))) = B.idealNorm E u →
  ∃ n₀ u₀ n₀' u₀' : B.K, n₀ ∈ monomials (pullback C.X C.π) z ∧ n₀' ∈ monomials (pullback C.X C.π) z ∧ u₀ ∈ z ∧ u₀' ∈ z ∧
    HasUnitCoeff z (composeExpansions (expansionOfList l).τ p.τ u₀) ∧ HasUnitCoeff z (composeExpansions (expansionOfList l).τ p.τ u₀') ∧
    let F₀ := MvPowerSeries.C n₀⁻¹ * composeExpansions (expansionOfList l).τ p.τ (n₀ * u₀)
    let G₀ := MvPowerSeries.C n₀'⁻¹ * composeExpansions (expansionOfList l).τ p.τ (n₀' * u₀')
    HasCoeffsIn z F₀ ∧ HasCoeffsIn z G₀ ∧ HasUnitCoeff z (degreeZeroPartInr G₀) ∧ HasUnitCoeff z (F₀ * degreeZeroPartInr G₀ - G₀ * degreeZeroPartInr F₀)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallCodimRankConditions
