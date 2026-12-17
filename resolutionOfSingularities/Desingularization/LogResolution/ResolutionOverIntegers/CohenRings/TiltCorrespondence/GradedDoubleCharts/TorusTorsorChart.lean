import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdaptedZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NoetherianAffineReplacement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LogCoordinateCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalDimensionCounts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

noncomputable def coordinateValue {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (l : Fin c.n) : K := ((c.xA l : c.A) : K)

variable {p : ℕ} [Fact p.Prime]

def IsTorsorProductChartOver {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
    [IsScalarTower Λ K₁ K₂] {j₁ j₂ r : ℕ} (F₁ : EquivariantBoundaryVariety Λ K₁ j₁) (F₂ : EquivariantBoundaryVariety Λ K₂ j₂)
    (wL : (Fin j₁ → ℤ) → (Fin j₂ → ℤ)) (wX : Fin r → (Fin j₂ → ℤ)) (X : Fin r → K₂) (α : Fin r → ℕ)
    (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (B₁ : Subalgebra Λ K₁)
    (zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X) : Prop :=
  zc₁.A ≤ B₁ ∧ spec B₁ ⊆ spec zc₁.A ∧
  ∃ (I : Finset (Fin r)) (J : Finset (Fin zc₁.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (lam : Fin r → K₂),
    J ⊆ zc₁.C.xs ∧
    (∀ l ∈ zc₁.C.xs, l ∉ J → coordinateValue zc₁ l ≠ 0 ∧ (coordinateValue zc₁ l)⁻¹ ∈ B₁) ∧
    (∀ i (hi : i ∈ I), lam i * algebraMap K₁ K₂ (coordinateValue zc₁ (μ ⟨i, hi⟩).1) = X i ∧ zc₁.C.α (μ ⟨i, hi⟩).1 = α i ∧
      ∃ l, coordinateValue zc₁ (μ ⟨i, hi⟩).1 ∈ F₁.G.pc l ∧ lam i ∈ F₂.G.pc (wX i - wL l)) ∧
    AlgebraicIndependent K₁ (fun i : Fin r => if i ∈ I then lam i else X i) ∧
    zc₂.A = Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) B₁ : Subalgebra Λ K₂) : Set K₂) ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}) ∧
    spec zc₂.A = {R | R ∈ F₂.X ∧ ∀ a ∈ B₁, algebraMap K₁ K₂ a ∈ R} ∧
    ∃ (σ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) (Φ : zc₁.S →+* zc₂.S),
      (∀ l i, σ l = Sum.inl i → coordinateValue zc₂ l = X i) ∧
      (∀ l (l' : {l // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc₁.C.coord l'.1) = zc₂.C.coord l) ∧
      (∀ l (i : {i // i ∈ I}), σ l = Sum.inr (Sum.inr i) →
        ∃ x : zc₂.A, (x : K₂) = lam i.1 ∧ zc₂.fch.ι x = Ideal.Quotient.mk _ (zc₂.C.coord l)) ∧
      (∀ (a : zc₁.A) (x : zc₂.A) (s₀ : zc₁.S), (x : K₂) = algebraMap K₁ K₂ (a : K₁) →
        zc₁.fch.ι a = Ideal.Quotient.mk _ s₀ → zc₂.fch.ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
      (∀ l, l ∈ zc₂.C.xs ↔ ∃ i, σ l = Sum.inl i) ∧ (∀ l i, σ l = Sum.inl i → zc₂.C.α l = α i)

def ExistsTorusTorsorWithLogCharts (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj : ℕ) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ → F₁.X = spec A₁ → F₁.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₁ t →
    (∀ R ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R) → (∃ R ∈ F₁.X, (1 : K₁) ∉ pullback F₁.X F₁.π R) →
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra K₁ K₂) (_ : Algebra Λ K₂) (_ : IsScalarTower Λ K₁ K₂)
      (_ : FaithfulSMul Λ K₂) (r : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ ∧ F₂.X = spec AA₀ ∧ IsSurjectiveOnLocalRings F₁.X F₂.X ∧ IsLocallyTrivialGradedFibration F₁.G F₂.G F₁.X F₂.X ∧ F₂.p = F₁.p ∧
      (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = pullToExtension F₁.X (pullback F₁.X F₁.π) R) ∧
      (∀ i, 1 ≤ α i) ∧
      (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, (X i : K₂) ^ α i}) ∧
      (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) ∧
      (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA₀) → i = i') ∧
      (∀ (l : Fin jj → ℤ) (f : K₁), f ∈ F₁.G.pc l → algebraMap K₁ K₂ f ∈ F₂.G.pc (extendWeight jj r l)) ∧
      (∀ i, (X i : K₂) ∈ F₂.G.pc (torusWeight jj r i)) ∧
      (∀ R ∈ F₂.X, IsStrictNormalCrossingsPrincipal (pullback F₂.X F₂.π) R) ∧
      HasLogCoordinateCharts F₂ α X ∧
      (∀ R₂ ∈ F₂.X, (1 : K₂) ∉ pullback F₂.X F₂.π R₂ →
        ∀ (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (R₁ : Subalgebra Λ K₁),
          IsHomogeneousZariskiChart F₁ zc₁ → R₁ ∈ spec zc₁.A → Dominates (comapBase R₂) R₁ →
          ∃ (a : K₁) (la : Fin jj → ℤ) (zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X),
            a ∈ A₁ ∧ a ∈ F₁.G.pc la ∧ a ≠ 0 ∧ R₁ ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) ∧ R₂ ∈ spec zc₂.A ∧ IsHomogeneousZariskiChart F₂ zc₂ ∧
            zc₂.A = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse AA₀ (algebraMap K₁ K₂ a) ∧
            IsTorsorProductChartOver F₁ F₂ (extendWeight jj r) (torusWeight jj r) (fun i => (X i : K₂)) α zc₁ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) zc₂)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
