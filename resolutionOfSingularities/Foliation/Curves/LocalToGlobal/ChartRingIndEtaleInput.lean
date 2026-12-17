import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def ChartRingIndEtaleOverRegularLocal (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ (Cq : Ω → ℝ), S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →

    (IsDomain (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) ∧ IsIntegrallyClosed (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) ∧
      ∃ _ : IsRegularLocalRing (S.chartPolynomialLocalization c (S.scaleExponent s0 M)),
        Ideal.span {a : S.chartPolynomialLocalization c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} =
          IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) ∧
        ringKrullDim (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧

    (∃ hle : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartScaledHenselization c (S.scaleExponent s0 M),
      IsIntegrallyClosed (S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧
      @Algebra.LocalIndEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) _ _
        (Subalgebra.inclusion hle).toRingHom.toAlgebra) ∧

    ((IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E) : Set E) ⊆ S.kummerExtension c ∧
      ∀ z ∈ S.kummerExtension c, IsAlgebraic (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) z) ∧

    ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ringKrullDim (S.chartPolynomialLocalization c (S.scaleExponent s0 M))

end Foliation.Curves.LocalToGlobal
