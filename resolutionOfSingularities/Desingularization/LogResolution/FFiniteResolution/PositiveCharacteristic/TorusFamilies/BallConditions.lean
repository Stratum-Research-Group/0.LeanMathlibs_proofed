import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsImageOrCubeWitness (i : K →ₐ[k] K') (π : IdealSheaf k K) (y : Subalgebra k K) (T n u : K') : Prop :=
  (∃ n₁ ∈ monomials π y, ∃ u₁ ∈ y, n = i n₁ ∧ u = i u₁) ∨ (n = T ∧ u = 1)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def RankConditionAtBallPoint : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : TorusVarietyWithBoundary k B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → A.HasCodimLE (m + 1) → ∀ y ∈ V, RankCodimAt A.c y (m + 1)

def RankConditionTransport : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : TorusVarietyWithBoundary k B.K B.j) c J' (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → ∀ y ∈ V, ∀ z ∈ C.X, Dominates z (y.map i) → RankCodimAt A.c y (m + 1) →
  T ∈ monomials (pullback C.X C.π) z ∧ (c.HasUnitRadiusAt z ∨
  ∃ l, c.IsPresentationWordAt z l ∧ ∃ (ρ : ℕ) (n u n' u' : Fin ρ → B.K), Algebra.trdeg k B.K ≤ (ρ + (m + 1) : ℕ) ∧
    (∀ a, n a ∈ monomials (pullback C.X C.π) z ∧ n' a ∈ monomials (pullback C.X C.π) z ∧ u a ∈ z ∧ u' a ∈ z ∧
      HasUnitCoeff z ((wordExpansion l).τ (u a)) ∧ HasUnitCoeff z ((wordExpansion l).τ (u' a))) ∧
    RatiosAlgIndependent z (fun a => MvPowerSeries.C (n a)⁻¹ * (wordExpansion l).τ (n a * u a)) (fun a => MvPowerSeries.C (n' a)⁻¹ * (wordExpansion l).τ (n' a * u' a)) ∧
    ∀ a, IsImageOrCubeWitness i A.boundaryIdeal y T (n a) (u a) ∧ IsImageOrCubeWitness i A.boundaryIdeal y T (n' a) (u' a))

def BallPresentationCoeffSmall : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : TorusVarietyWithBoundary k B.K B.j) c J',
  IsBallLocalization A B i T N s V C c J' → ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p →
  ∀ n₁ ∈ monomials A.boundaryIdeal y, ∀ u₁ ∈ y, ∀ d, d ≠ 0 → ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a

def AdjoinedPairTranscendental : Prop := ∀ (A B : LocalizedFrame k) i T N s V (C : TorusVarietyWithBoundary k B.K B.j) c J' (c' : PresentationChain C C.X) (mb : PresentationFamily C.X)
    (E : IdealSheaf k B.K) (l : List (LocalPresentation k B.K)) (p : LocalPresentation k B.K),
  IsBallLocalization A B i T N s V C c J' → c'.M = c.M ++ [mb] → (∀ z ∈ C.X, ∀ p ∈ mb.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) →
  B.F.IsAdmissibleIdeal B.space E → (∀ z ∈ C.X, IsPrincipalAt (pullback B.space E) z) →
  ∀ u ∈ C.tube C.X, ∀ z ∈ C.X, u.HasCenterOn z → ¬ IsUnitIn z T → c.IsPresentationWordAt z l → p ∈ mb.presentationsAt z →
  ∀ y ∈ V, Dominates z (y.map i) → ∀ f ∈ y, (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') →
  ∀ p₀, IsBallPresentation i A.boundaryIdeal y ![T] T p₀ → ∀ d, d ≠ 0 → u.v (coeff d (p₀.τ (i f))) = B.idealNorm E u →
  ∃ n₀ u₀ n₀' u₀' : B.K, n₀ ∈ monomials (pullback C.X C.π) z ∧ n₀' ∈ monomials (pullback C.X C.π) z ∧ u₀ ∈ z ∧ u₀' ∈ z ∧
    HasUnitCoeff z (compExpansion (wordExpansion l).τ p.τ u₀) ∧ HasUnitCoeff z (compExpansion (wordExpansion l).τ p.τ u₀') ∧
    let F₀ := MvPowerSeries.C n₀⁻¹ * compExpansion (wordExpansion l).τ p.τ (n₀ * u₀)
    let G₀ := MvPowerSeries.C n₀'⁻¹ * compExpansion (wordExpansion l).τ p.τ (n₀' * u₀')
    HasCoeffsIn z F₀ ∧ HasCoeffsIn z G₀ ∧ HasUnitCoeff z (inrDegreeZeroPart G₀) ∧ HasUnitCoeff z (F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions
