import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LogCoordinateCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartsNearBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  IsLocalRing
universe u

def ExistsGradedRegularPresentation {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u}
    [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (jj r : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r))
    (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ → F₂.X = spec AA₀ → (∀ i, 1 ≤ α i) → (∀ R ∈ F₂.X, IsStrictNormalCrossingsPrincipal (pullback F₂.X F₂.π) R) →
    (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, (X i : K₂) ^ α i}) →
    (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) → (∀ i, (X i : K₂) ∈ F₂.G.pc (torusWeight jj r i)) →
    F₂.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₂ t →
    ∃ (N₀ : ℕ) (w₀ : Fin r ⊕ Fin N₀ → (Fin (jj + r) → ℤ)) (ψ₀ : PresentationRing Λ r N₀ →ₐ[Λ] AA₀) (y₀ : Fin N₀)
      (y' : Fin m → Fin N₀) (G₀ : Finset (PresentationRing Λ r N₀)),
      Function.Surjective ψ₀ ∧ (∀ i, ψ₀ (MvPolynomial.X (Sum.inl i)) = X i) ∧ (∀ i, w₀ (Sum.inl i) = torusWeight jj r i) ∧
      (∀ v, ((ψ₀ (MvPolynomial.X v) : AA₀) : K₂) ∈ F₂.G.pc (w₀ v)) ∧
      RingHom.ker ψ₀.toRingHom = Ideal.span (G₀ : Set (PresentationRing Λ r N₀)) ∧
      (∀ g ∈ G₀, ∃ e, MvPolynomial.IsWeightedHomogeneous w₀ g e) ∧
      Function.Injective y' ∧ (∀ l, y' l ≠ y₀) ∧
      w₀ (Sum.inr y₀) = -(∑ i, α i • torusWeight jj r i) ∧
      ψ₀ ((p : PresentationRing Λ r N₀) - monomialX α * MvPolynomial.X (Sum.inr y₀)) = 0 ∧
      (∀ l, w₀ (Sum.inr (y' l)) = -(∑ i, α i • torusWeight jj r i) ∧
        ψ₀ (MvPolynomial.C (t l) - monomialX α * MvPolynomial.X (Sum.inr (y' l))) = 0) ∧
      IsRegularRing (PresentationRing Λ r N₀ ⧸ RingHom.ker ψ₀.toRingHom) ∧ monomialX (Λ := Λ) (N := N₀) α ∉ RingHom.ker ψ₀.toRingHom

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
