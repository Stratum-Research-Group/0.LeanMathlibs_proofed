import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorsorBoundaryCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def ExistsProductZariskiChartWithCoordValues (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K₁ K₂ : Type u) [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂]
    [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] (jj r : ℕ) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r))
    (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (a : K₁) (la : Fin jj → ℤ) (I : Finset (Fin r))
    (J : Finset (Fin zc₁.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (X : Fin r → K₂) (α : Fin r → ℕ),
    0 < r → IsHomogeneousZariskiChart F₁ zc₁ → a ∈ zc₁.A → a ∈ F₁.G.pc la → a ≠ 0 → F₂.p = F₁.p →
    (∀ (l : Fin jj → ℤ) (f : K₁), f ∈ F₁.G.pc l → algebraMap K₁ K₂ f ∈ F₂.G.pc (extendWeight jj r l)) →
    (∀ i, X i ∈ F₂.G.pc (torusWeight jj r i)) → (∀ i, 1 ≤ α i) → J ⊆ zc₁.C.xs →
    (∀ l ∈ zc₁.C.xs, l ∉ J → coordinateValue zc₁ l ≠ 0 ∧ (coordinateValue zc₁ l)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) →
    (∀ i (hi : i ∈ I), zc₁.C.α (μ ⟨i, hi⟩).1 = α i) →
    AlgebraicIndependent K₁ (fiberCoordinate zc₁ μ X) →
    spec (productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (fiberCoordinate zc₁ μ X) X) ⊆ F₂.X →
    (∀ R ∈ spec (productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (fiberCoordinate zc₁ μ X) X), pullback F₂.X F₂.π R = spanIn R {∏ i, X i ^ α i}) →
    ∃ zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X,
      IsHomogeneousZariskiChart F₂ zc₂ ∧ zc₂.A = productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (fiberCoordinate zc₁ μ X) X ∧
      ∃ (σ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) (Φ : zc₁.S →+* zc₂.S),
        (∀ l, coordinateValue zc₂ l = Sum.elim X (Sum.elim (fun l' => algebraMap K₁ K₂ (coordinateValue zc₁ l'.1))
          (fun i => fiberCoordinate zc₁ μ X i.1)) (σ l)) ∧
        (∀ l (l' : {l // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc₁.C.coord l'.1) = zc₂.C.coord l) ∧
        (∀ (b : zc₁.A) (y : zc₂.A) (s₀ : zc₁.S), (y : K₂) = algebraMap K₁ K₂ (b : K₁) →
          zc₁.fch.ι b = Ideal.Quotient.mk _ s₀ → zc₂.fch.ι y = Ideal.Quotient.mk _ (Φ s₀)) ∧
        (∀ l, l ∈ zc₂.C.xs ↔ ∃ i, σ l = Sum.inl i) ∧ (∀ l i, σ l = Sum.inl i → zc₂.C.α l = α i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
