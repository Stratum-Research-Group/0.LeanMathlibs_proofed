import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HahnEmbedding.HahnSeriesAutomorphismConditions
open Set
open scoped NNReal

universe u v w x

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.AbsorbingWords

def FiniteNearbyPointsAgreeingOnPBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ K : Type u) (Ω : Type v) [Field κ] [CharP κ p] [Field K] [Algebra κ K]
    [Algebra.EssFiniteType κ K] [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω], IsFFinite κ p →
    ∀ (D : ℕ) (t : Fin D → K), IsPBasis p t → ∀ (Q : K →+* Ω) (ρ : ℝ), ρ < 1 → (∀ c : κ, ‖Q (algebraMap κ K c)‖ ≤ 1) →
    {Q' : K →+* Ω | (∀ f, ‖Q' f‖ = ‖Q f‖) ∧ (∀ c : κ, ‖Q' (algebraMap κ K c) - Q (algebraMap κ K c)‖ ≤ ρ) ∧
      ∀ i, Q' (t i) = Q (t i)}.Finite

def HasCountableNearbyFiber {k K F : Type*} [Field k] [Field K] [NormedField F] [IsUltrametricDist F] [Algebra k K] [Algebra k F] {n : ℕ}
    (t : Fin n → K) (Q : K →ₐ[k] F) : Prop :=
  {Q' : K →ₐ[k] F | IsNear Q Q' ∧ ∀ i, Q' (t i) = Q (t i)}.Countable

def CountableNearbyFiberOfEssFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type w) (g K : Type u) (Ω : Type v) [Field k] [Field g] [CharP g p] [Field K] [Algebra g K]
    [Algebra.EssFiniteType g K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω], IsFFinite g p →
    ∀ (D : ℕ) (t : Fin D → K), IsPBasis p t → ∀ Q : K →ₐ[k] Ω, (∀ c : g, ‖Q (algebraMap g K c)‖ ≤ 1) → HasCountableNearbyFiber t Q

def FlatSupportBoundOfCountableFibers : Prop :=
  ∀ (k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ]
    [IsAlgClosed κ] (n : ℕ) (t : Fin n → K),
    ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)) →
    ∀ y : Desingularization.AbsorbingWords.EmbeddingClass k K (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ Q, Desingularization.AbsorbingWords.embeddingClass Q = y → HasCountableNearbyFiber t Q) →
      (∀ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
        (∀ f, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (P f) = P f) → g • y = y) →
      ∃ A : Set κ, (AlgebraicIndependent.matroid κ₀ κ).IsFlat A ∧
        (AlgebraicIndependent.matroid κ₀ κ).eRk A ≤ n ∧
        ∀ σ : κ ≃ₐ[κ₀] κ, (∀ a ∈ A, σ a = a) → Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ • y = y

def FiniteSupportAndNilpotentOfCountableFibers : Prop :=
  ∀ (k : Type u) (K : Type w) (κ₀ : Type x) (κ : Type v) [Field k] [Field K] [Field κ₀] [Field κ]
    [Algebra k K] [Algebra k κ₀] [Algebra κ₀ κ] [Algebra k κ] [IsScalarTower k κ₀ κ]
    [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (t : Fin n → K),
    ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite univ →
    ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ f γ, (P f).coeff γ ∈ range (algebraMap κ₀ κ)),
    (∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ f, ‖Q f‖ = ‖P f‖) → HasCountableNearbyFiber t Q) →
    letI : MulDistribMulAction (κ ≃ₐ[κ₀] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
      MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hP)
    Desingularization.AbsorbingWords.HasBoundedRankSupport (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) (Desingularization.AbsorbingWords.equivariantPerm P) n ∧
    ∀ H : Subgroup (Desingularization.AbsorbingWords.equivariantPerm P), Desingularization.AbsorbingWords.IsConnected (κ ≃ₐ[κ₀] κ) (AlgebraicIndependent.matroid κ₀ κ) H →
      Group.IsNilpotent H ∧ ∀ h ∈ H, h ^ p ^ n = 1

def IsDerivationOn {Ω : Type v} [Field Ω] (E : Subring Ω) (δ : Ω → Ω) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, δ (x + y) = δ x + δ y) ∧ ∀ x ∈ E, ∀ y ∈ E, δ (x * y) = x * δ y + y * δ x

def ThickComapOfBoundedDerivations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type u) (Ω : Type v) [Field K] [CharP K p] [Field Ω] (w : Valuation Ω ℝ≥0)
    (D : ℕ) (t : Fin D → K), IsPBasis p t → ∀ (R : Subring K), (∀ f : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b) →
    (∀ i, t i ∈ R) → ∀ (Q : K →+* Ω) (E : Subring Ω), (∀ f ∈ R, Q f ∈ E) →
    ∀ (δ : Fin D → Ω → Ω) (C : ℝ≥0), (∀ j, IsDerivationOn E (δ j)) → (∀ j, ∀ x ∈ E, w (δ j x) ≤ C * w x) →
    (Matrix.of fun j i => δ j (Q (t i))).det ≠ 0 → IsThick p (w.comap Q)

def ExistsBoundedDualDerivationsOfThick : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (D : ℕ) (t : Fin D → K),
    IsPBasis p t → IsThick p v → ∃ (d : Fin D → Derivation ℤ K K) (C : ℝ≥0),
      (∀ i j, d i (t j) = if i = j then 1 else 0) ∧ ∀ i f, v (d i f) ≤ C * v f

def ThickComapOfPIndependentPreserved : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K₀ K : Type u) [Field K₀] [Field K] [CharP K p] [Algebra K₀ K] (v : Valuation K ℝ≥0),
    (∀ (m : ℕ) (b : Fin m → K₀), IsPIndependent p b → IsPIndependent p fun i => algebraMap K₀ K (b i)) → IsThick p v →
    IsThick p (v.comap (algebraMap K₀ K))

end Desingularization.LogResolution.ThickLocalUniformization
