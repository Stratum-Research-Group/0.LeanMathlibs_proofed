import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SupportBoundReductions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField ExistsAutMovingCoeffTwoGrounds StabilizedHasFlatSupportRankLeTrdeg FiniteSupportAndConnectedSubgroupsNilpotent CoeffsInBaseField

universe u v w x

def ExistsGroupElementMovingSeries : Prop :=
  ∀ (k₀ k : Type u) (κ : Type v) [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ] [Algebra k (OfResidueField κ)]
    [IsAlgClosed κ], CompatibleResidueGround k₀ k κ →
    ∀ (A : IntermediateField k₀ κ) [IsAlgClosed A] (b b' : OfResidueField κ) (γ : ℝ),
    b.coeff γ ∉ A → (∀ δ < γ, b.coeff δ ∈ A) → (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) →
    ∃ ρ ∈ gradedTrivial k (OfResidueField κ), ρ b = b' ∧ ∀ c : OfResidueField κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c

def ExistsFixingFlatRankLe : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ] [TeichmullerSeries.Parameters κ]
    [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ]
    [Algebra k (OfResidueField κ)] [IsAlgClosed κ] (hT : CompatibleResidueGround k₀ k κ) (n : ℕ), Algebra.trdeg k K ≤ n →
    ∀ (P : K →ₐ[k] OfResidueField κ), (∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) →
    ∀ y : NearQuotient k K (OfResidueField κ),
      (∀ g : isometries k (OfResidueField κ), (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) ∈ gradedTrivial k (OfResidueField κ) →
        (∀ f, (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (P f) = P f) → g • y = y) →
      ∃ A : Set κ, (AlgebraicIndependent.matroid κ₀ κ).IsFlat A ∧
        (AlgebraicIndependent.matroid κ₀ κ).eRk A ≤ n ∧
        ∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → hT.coeffAut σ • y = y

def FiniteSupportConnectedNilpotent : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k₀] [Field k] [Field K] [Field κ₀] [Field κ] [TeichmullerSeries.Parameters κ]
    [Algebra k K] [Algebra k₀ κ₀] [Algebra κ₀ κ] [Algebra k₀ κ] [IsScalarTower k₀ κ₀ κ]
    [Algebra k (OfResidueField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k₀ p]
    (hT : CompatibleResidueGround k₀ k κ) (n : ℕ),
    Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    ∀ (P : K →ₐ[k] OfResidueField κ) (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)),
    letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerms P) :=
      MulDistribMulAction.compHom (equivariantPerms P) (hT.coeffAutOfPoint P hP)
    HasBoundedSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) (equivariantPerms P) n ∧
    ∀ H : Subgroup (equivariantPerms P), IsConnectedSubgroup (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H →
      Group.IsNilpotent H ∧ ∀ h ∈ H, h ^ p ^ n = 1

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
