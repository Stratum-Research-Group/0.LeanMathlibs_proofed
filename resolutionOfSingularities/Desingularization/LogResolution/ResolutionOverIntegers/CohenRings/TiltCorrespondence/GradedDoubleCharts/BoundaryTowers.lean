import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.FromZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃]
  [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃]
  [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]

def IsBoundaryTower {m jj r : ℕ} (t : Fin m → Λ) (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁)
    (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r))
    (AA : Subalgebra Λ K₃) : Prop :=
  (F.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t ∧ Nonempty (QuasiProjectiveSections F) ∧ (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧
    (∃ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R) ∧ IsBoundaryConnected F) ∧
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ ∧ F₁.X = spec A₁ ∧ IsSurjectiveOnLocalRings F.X F₁.X ∧ IsLocallyTrivialGradedFibration F.G F₁.G F.X F₁.X ∧ F₁.p = F.p ∧
    (∀ R₁ ∈ F₁.X, pullback F₁.X F₁.π R₁ = pullToExtension F.X (pullback F.X F.π) R₁) ∧
    (∀ (l : Fin jj → ℤ) (f : K), f ∈ F.G.pc l → algebraMap K K₁ f ∈ F₁.G.pc l) ∧
    (∀ R₁ ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R₁)) ∧
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ ∧ F₂.X = spec AA₀ ∧ IsSurjectiveOnLocalRings F₁.X F₂.X ∧ IsLocallyTrivialGradedFibration F₁.G F₂.G F₁.X F₂.X ∧ F₂.p = F₁.p ∧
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
          IsTorsorProductChartOver F₁ F₂ (extendWeight jj r) (torusWeight jj r) (fun i => (X i : K₂)) α zc₁ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) zc₂)) ∧
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ F₃.X = spec AA ∧ IsSurjectiveOnLocalRings F₂.X F₃.X ∧ IsLocallyTrivialGradedFibration F₂.G F₃.G F₂.X F₃.X ∧ F₃.p = F₂.p ∧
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
      IsFreeConormalPresentation w ψ F₂.p α t g₀ h f δ₁)
end

def ExistsAdaptedProductChart (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K K₁ K₂ K₃ : Type u) [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂]
    [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
    [IsScalarTower Λ K₂ K₃] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] [FaithfulSMul Λ K₃] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂)
    (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃) (ι : K →ₐ[Λ] K₃)
    (X₃ : Fin r → K₃),
    IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA →
    (∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x))) →
    (∀ i, X₃ i = algebraMap K₂ K₃ (X i : K₂)) →
    ∀ R ∈ F₃.X, (1 : K₃) ∉ pullback F₃.X F₃.π R →
    ∀ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (R₀ : Subalgebra Λ K),
      IsHomogeneousZariskiChart F zc → R₀ ∈ spec zc.A → (∀ x ∈ R₀, ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) →
      ∃ zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X,
        R ∈ spec zh.A ∧ IsHomogeneousZariskiChart F₃ zh ∧ IsAdaptedZariskiChart F₃ AA α X₃ zh ∧ IsProductZariskiChartOver F F₃ ι X₃ α zc zh

def IsLocallyMixedLaurentWithGenericFibersOfTowers (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K K₁ K₂ K₃ : Type u) [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂]
    [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
    [IsScalarTower Λ K₂ K₃] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] [FaithfulSMul Λ K₃] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂)
    (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃) (ι : K →ₐ[Λ] K₃)
    (X₃ : Fin r → K₃),
    IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA →
    (∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x))) →
    (∀ i, X₃ i = algebraMap K₂ K₃ (X i : K₂)) →
    ∀ (_ : Algebra K K₃) (_ : IsScalarTower Λ K K₃), (∀ x : K, algebraMap K K₃ x = ι x) →
      IsLocallyMixedLaurentOver F.X F₃.X ∧ HasGenericPointOfFibers F.X F₃.X

def PullbackMonomialIdealIsPower (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K K₁ K₂ K₃ : Type u) [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂]
    [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
    [IsScalarTower Λ K₂ K₃] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] [FaithfulSMul Λ K₃] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂)
    (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃) (ι : K →ₐ[Λ] K₃)
    (X₃ : Fin r → K₃),
    IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA →
    (∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x))) →
    (∀ i, X₃ i = algebraMap K₂ K₃ (X i : K₂)) →
    ∀ (Tm : IdealSheaf Λ K) (r₀ : ℕ), 0 < r₀ →
      (∀ R ∈ F.X, ∃ t', Tm R = spanIn R {t'} ∧ pullback F.X F.π R = spanIn R {t' ^ r₀}) →
      ∃ γ : Fin r → ℕ, (∀ i, α i = r₀ * γ i) ∧
        ∀ R' ∈ F₃.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R') → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') →
          ∀ t', Tm R₀ = spanIn R₀ {t'} → ∃ u, IsUnitIn R' u ∧ ι t' = u * ∏ i, X₃ i ^ γ i

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
