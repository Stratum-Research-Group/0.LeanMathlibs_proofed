import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LocallyTrivialFibration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalDimensionCounts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsGradedPresentationJacobianUnimodular (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ} [Fact p₀.Prime]
    [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) : Prop :=
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (jj r : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r))
    (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ → F₂.X = spec AA₀ → (∀ i, 1 ≤ α i) → (∀ R ∈ F₂.X, IsStrictNormalCrossingsPrincipal (pullback F₂.X F₂.π) R) →
    (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, (X i : K₂) ^ α i}) →
    (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) → (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA₀) → i = i') →
    (∀ i, (X i : K₂) ∈ F₂.G.pc (torusWeight jj r i)) →
    F₂.p = p₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₂ t →
    ∃ (K₃ : Type u) (_ : Field K₃) (_ : Algebra K₂ K₃) (_ : Algebra Λ K₃) (_ : IsScalarTower Λ K₂ K₃)
      (_ : FaithfulSMul Λ K₃) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ F₃.X = spec AA ∧ IsSurjectiveOnLocalRings F₂.X F₃.X ∧ IsLocallyTrivialGradedFibration F₂.G F₃.G F₂.X F₃.X ∧ F₃.p = F₂.p ∧
      (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = pullToExtension F₂.X (pullback F₂.X F₂.π) R) ∧
      (∀ (l : Fin (jj + r) → ℤ) (x : K₂), x ∈ F₂.G.pc l → algebraMap K₂ K₃ x ∈ F₃.G.pc l) ∧
      (∀ R ∈ F₃.X, IsStrictNormalCrossingsPrincipal (pullback F₃.X F₃.π) R) ∧
      ∃ (N c : ℕ) (w : Fin r ⊕ Fin N → (Fin (jj + r) → ℤ)) (ψ : PresentationRing Λ r N →ₐ[Λ] AA)
        (f : Fin c → PresentationRing Λ r N) (g₀ : PresentationRing Λ r N) (G : Set (PresentationRing Λ r N)),
        Function.Surjective ψ ∧
        (∀ i, ((ψ (MvPolynomial.X (Sum.inl i)) : AA) : K₃) = algebraMap K₂ K₃ (X i)) ∧
        (∀ i, w (Sum.inl i) = torusWeight jj r i) ∧
        (∀ v, ((ψ (MvPolynomial.X v) : AA) : K₃) ∈ F₃.G.pc (w v)) ∧
        RingHom.ker ψ.toRingHom = Ideal.span G ∧ (∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) ∧
        MvPolynomial.IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i))) ∧
        ψ ((F₂.p : PresentationRing Λ r N) - monomialX α * g₀) = 0 ∧
        (∀ i, ∃ e, MvPolynomial.IsWeightedHomogeneous w (f i) e) ∧ (∀ i, ψ (f i) = 0) ∧
        RingHom.ker ψ.toRingHom ≤
          Ideal.span (Set.range f ∪ {(F₂.p : PresentationRing Λ r N) - monomialX α * g₀}) ⊔ RingHom.ker ψ.toRingHom ^ 2 ∧
        Ideal.span (Set.range fun σ : Fin c → Fin N => jacobianMinor f σ) ⊔ RingHom.ker ψ.toRingHom ⊔
          Ideal.span {(F₂.p : PresentationRing Λ r N), monomialX α} = ⊤

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation {Λ : Type u} [CommRing Λ] {A : Type*} [CommRing A] [Algebra Λ A] {r N c m : ℕ} {M : Type*} [AddCommMonoid M]
    (w : Fin r ⊕ Fin N → M) (ψ : PresentationRing Λ r N →ₐ[Λ] A) (p : ℕ) (α : Fin r → ℕ) (t : Fin m → Λ)
    (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N) : Prop :=
  MvPolynomial.IsWeightedHomogeneous w δ₁ 0 ∧ δ₁ - 1 ∈ RingHom.ker ψ.toRingHom ∧
  (∀ k, (∃ e, MvPolynomial.IsWeightedHomogeneous w (f k) e) ∧ ψ (f k) = 0) ∧
  (∀ x ∈ RingHom.ker ψ.toRingHom, δ₁ * x ∈ Ideal.span (Set.range f ∪ {(p : PresentationRing Λ r N) - monomialX α * g₀} ∪
      Set.range (fun l => MvPolynomial.C (t l) - monomialX α * h l))) ∧
  ∀ 𝔔 : Ideal (PresentationRing Λ r N), ∀ _ : 𝔔.IsPrime, RingHom.ker ψ.toRingHom ≤ 𝔔 →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun k : Fin (1 + m + c) => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔)
      (Fin.append (Fin.append ![(p : PresentationRing Λ r N) - monomialX α * g₀] (fun l => MvPolynomial.C (t l) - monomialX α * h l)) f k))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsGradedPresentationFreeConormal (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ} [Fact p₀.Prime]
    [CharP κ p₀] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) : Prop :=
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (jj r : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r))
    (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ → F₂.X = spec AA₀ → (∀ i, 1 ≤ α i) → (∀ R ∈ F₂.X, IsStrictNormalCrossingsPrincipal (pullback F₂.X F₂.π) R) →
    (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, (X i : K₂) ^ α i}) →
    (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) → (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA₀) → i = i') →
    (∀ i, (X i : K₂) ∈ F₂.G.pc (torusWeight jj r i)) →
    F₂.p = p₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₂ t →
    ∃ (K₃ : Type u) (_ : Field K₃) (_ : Algebra K₂ K₃) (_ : Algebra Λ K₃) (_ : IsScalarTower Λ K₂ K₃)
      (_ : FaithfulSMul Λ K₃) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ F₃.X = spec AA ∧ IsSurjectiveOnLocalRings F₂.X F₃.X ∧ IsLocallyTrivialGradedFibration F₂.G F₃.G F₂.X F₃.X ∧ F₃.p = F₂.p ∧
      (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = pullToExtension F₂.X (pullback F₂.X F₂.π) R) ∧
      (∀ (l : Fin (jj + r) → ℤ) (x : K₂), x ∈ F₂.G.pc l → algebraMap K₂ K₃ x ∈ F₃.G.pc l) ∧
      (∀ R ∈ F₃.X, IsStrictNormalCrossingsPrincipal (pullback F₃.X F₃.π) R) ∧
      ∃ (N : ℕ) (w : Fin r ⊕ Fin N → (Fin (jj + r) → ℤ)) (ψ : PresentationRing Λ r N →ₐ[Λ] AA)
        (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (G : Set (PresentationRing Λ r N))
        (c : ℕ) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N),
        Function.Surjective ψ ∧
        (∀ i, ((ψ (MvPolynomial.X (Sum.inl i)) : AA) : K₃) = algebraMap K₂ K₃ (X i)) ∧
        (∀ i, w (Sum.inl i) = torusWeight jj r i) ∧
        (∀ v, ((ψ (MvPolynomial.X v) : AA) : K₃) ∈ F₃.G.pc (w v)) ∧
        RingHom.ker ψ.toRingHom = Ideal.span G ∧ (∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) ∧
        MvPolynomial.IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i))) ∧
        ψ ((F₂.p : PresentationRing Λ r N) - monomialX α * g₀) = 0 ∧
        (∀ l, MvPolynomial.IsWeightedHomogeneous w (h l) (-(∑ i, α i • w (Sum.inl i))) ∧
          ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0) ∧
        (∀ I : Finset (Fin r), I.Nonempty →
          ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => ψ (MvPolynomial.X (Sum.inl i))) '' (I : Set (Fin r)))),
            ∀ _ : P.IsPrime, IsRegularLocalRing (Localization.AtPrime P)) ∧
        (∀ i, (Ideal.span {ψ (MvPolynomial.X (Sum.inl i))} : Ideal AA).IsPrime) ∧
        (∀ i i', Ideal.span {ψ (MvPolynomial.X (Sum.inl i))} = (Ideal.span {ψ (MvPolynomial.X (Sum.inl i'))} : Ideal AA) →
          i = i') ∧
        IsFreeConormalPresentation w ψ F₂.p α t g₀ h f δ₁

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
