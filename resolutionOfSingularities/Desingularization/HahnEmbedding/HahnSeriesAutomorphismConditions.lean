import Desingularization.HahnEmbedding.RealHahnSeries

open Set

namespace Desingularization.AbsorbingWords
universe u v w x

def HahnSeriesSphericallyComplete : Prop := ∀ (κ : Type u) [Field κ], SphericallyComplete (RealHahnSeries κ)

def HahnSeriesIsAlgClosed : Prop := ∀ (κ : Type u) [Field κ] [IsAlgClosed κ], IsAlgClosed (RealHahnSeries κ)

def ExistsAutMovingCoeffNotMem : Prop :=
  ∀ (k : Type u) (κ : Type v) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (A : IntermediateField k κ) [IsAlgClosed A] (b b' : RealHahnSeries κ) (γ : ℝ),
    b.coeff γ ∉ A → (∀ δ < γ, b.coeff δ ∈ A) → (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) →
    ∃ ρ ∈ grTrivialAut k (RealHahnSeries κ), ρ b = b' ∧ ∀ c : RealHahnSeries κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c

def ExistsSupportRankLeTrdeg : Prop :=
  ∀ (k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ]
    [IsAlgClosed κ] (n : ℕ), Algebra.trdeg k K ≤ n →
    ∀ (P : K →ₐ[k] RealHahnSeries κ), (∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) →
    ∀ y : EmbeddingClass k K (RealHahnSeries κ),
      (∀ g : isometricAut k (RealHahnSeries κ), (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) ∈ grTrivialAut k (RealHahnSeries κ) →
        (∀ f, (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (P f) = P f) → g • y = y) →
      ∃ A : Set κ, (AlgebraicIndependent.matroid κ₀ κ).IsFlat A ∧
        (AlgebraicIndependent.matroid κ₀ κ).eRk A ≤ n ∧
        ∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → RealHahnSeries.coeffAutHom k σ • y = y

def ConnectedSubgroupNilpotentExponent : Prop :=
  ∀ (k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ]
    [IsAlgClosed κ] [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
    Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    ∀ (P : K →ₐ[k] RealHahnSeries κ) (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)),
    letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerm P) :=
      MulDistribMulAction.compHom (equivariantPerm P) (RealHahnSeries.coeffAutHomToStabilizer P hP)
    HasBoundedRankSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) (equivariantPerm P) n ∧
    ∀ H : Subgroup (equivariantPerm P), IsConnected (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H →
      Group.IsNilpotent H ∧ ∀ h ∈ H, h ^ p ^ n = 1

end Desingularization.AbsorbingWords
