import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAutomorphisms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w x

def ExistsAutMovingCoeffTwoGrounds : Prop :=
  ∀ (k₀ k : Type u) (κ : Type v) [Field k₀] [Field k] [Field κ] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)]
    [IsAlgClosed κ], CoeffsInBaseField k₀ k κ →
    ∀ (A : IntermediateField k₀ κ) [IsAlgClosed A] (b b' : RealHahnSeriesField κ) (γ : ℝ),
    b.coeff γ ∉ A → (∀ δ < γ, b.coeff δ ∈ A) → (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) →
    ∃ ρ ∈ gradedTrivial k (RealHahnSeriesField κ), ρ b = b' ∧ ∀ c : RealHahnSeriesField κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c

def StabilizedHasFlatSupportRankLeTrdeg : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ] [Algebra k₀ k]
    [Algebra k (RealHahnSeriesField κ)] [IsAlgClosed κ] (hT : CoeffsInBaseField k₀ k κ) (n : ℕ), Algebra.trdeg k K ≤ n →
    ∀ (P : K →ₐ[k] RealHahnSeriesField κ), (∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) →
    ∀ y : NearQuotient k K (RealHahnSeriesField κ),
      (∀ g : isometries k (RealHahnSeriesField κ), (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ) →
        (∀ f, (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (P f) = P f) → g • y = y) →
      ∃ A : Set κ, (AlgebraicIndependent.matroid κ₀ κ).IsFlat A ∧
        (AlgebraicIndependent.matroid κ₀ κ).eRk A ≤ n ∧
        ∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → hT.coeffAction σ • y = y

def FiniteSupportAndConnectedSubgroupsNilpotent : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ] [Algebra k₀ k]
    [Algebra k (RealHahnSeriesField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k₀ p]
    (hT : CoeffsInBaseField k₀ k κ) (n : ℕ),
    Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    ∀ (P : K →ₐ[k] RealHahnSeriesField κ) (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)),
    letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerms P) :=
      MulDistribMulAction.compHom (equivariantPerms P) (hT.coeffActionRestrict P hP)
    HasBoundedSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) (equivariantPerms P) n ∧
    ∀ H : Subgroup (equivariantPerms P), IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H →
      Group.IsNilpotent H ∧ ∀ h ∈ H, h ^ p ^ n = 1

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
