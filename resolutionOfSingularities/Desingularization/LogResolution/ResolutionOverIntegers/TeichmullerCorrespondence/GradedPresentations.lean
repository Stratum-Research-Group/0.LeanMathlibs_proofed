import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

def HasBoundaryChartsWithCoords {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] {n r : ℕ} (F₂ : EquivariantBoundaryVariety Λ K₂ n) (α : Fin r → ℕ)
    {AA₀ : Subalgebra Λ K₂} (X : Fin r → AA₀) : Prop :=
  ∀ R ∈ F₂.X, (1 : K₂) ∉ pullback F₂.X F₂.π R →
    ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart (k := Λ) (K := K₂) F₂.p (pullback F₂.X F₂.π) F₂.X, R ∈ spec zc.A ∧
      ∃ e : Fin r ↪ Fin zc.n, zc.C.xs = Finset.univ.map e ∧
        ∀ i, ((zc.σ (zc.C.coord (e i)) : zc.A) : K₂) = (X i : K₂) ∧ zc.C.α (e i) = α i

def ExistsGradedPresentation (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] : Prop :=
  ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] (jj r : ℕ) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r))
    (AA₀ : Subalgebra Λ K₂) (α : Fin r → ℕ) (X : Fin r → AA₀),
    IsNormalAffineChart AA₀ → F₂.X = spec AA₀ → (∀ i, 1 ≤ α i) → (∀ R ∈ F₂.X, IsStrictNormalCrossingsPrincipal (pullback F₂.X F₂.π) R) →
    (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, (X i : K₂) ^ α i}) →
    (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) → (∀ i, (X i : K₂) ∈ F₂.G.pc (torusWeight jj r i)) →
    (Ideal.span {(F₂.p : Λ)}).IsMaximal → HasBoundaryChartsWithCoords F₂ α X →
    ∃ (N₀ : ℕ) (w₀ : Fin r ⊕ Fin N₀ → (Fin (jj + r) → ℤ)) (ψ₀ : PresentationRing Λ r N₀ →ₐ[Λ] AA₀) (y₀ : Fin N₀)
      (G₀ : Finset (PresentationRing Λ r N₀)),
      Function.Surjective ψ₀ ∧ (∀ i, ψ₀ (MvPolynomial.X (Sum.inl i)) = X i) ∧ (∀ i, w₀ (Sum.inl i) = torusWeight jj r i) ∧
      (∀ v, ((ψ₀ (MvPolynomial.X v) : AA₀) : K₂) ∈ F₂.G.pc (w₀ v)) ∧
      RingHom.ker ψ₀.toRingHom = Ideal.span (G₀ : Set (PresentationRing Λ r N₀)) ∧
      (∀ g ∈ G₀, ∃ e, MvPolynomial.IsWeightedHomogeneous w₀ g e) ∧
      w₀ (Sum.inr y₀) = -(∑ i, α i • torusWeight jj r i) ∧
      ψ₀ ((F₂.p : PresentationRing Λ r N₀) - monomialX α * MvPolynomial.X (Sum.inr y₀)) = 0 ∧
      IsRegularRing (PresentationRing Λ r N₀ ⧸ RingHom.ker ψ₀.toRingHom) ∧ monomialX (Λ := Λ) (N := N₀) α ∉ RingHom.ker ψ₀.toRingHom ∧
      HasEtaleChartsNearBoundary (Λ := Λ) F₂.p r N₀ α (RingHom.ker ψ₀.toRingHom)

def SymmetricAlgebraProjectionIsLocallyTrivial (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (K₂ K₃ : Type u) [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (n : ℕ)
    (F₂ : EquivariantBoundaryVariety Λ K₂ n) (F₃ : EquivariantBoundaryVariety Λ K₃ n) (AA₀ : Subalgebra Λ K₂) (AA : Subalgebra Λ K₃) (φ : AA₀ →ₐ[Λ] AA) (g : AA₀),
    IsNormalAffineChart AA₀ → F₂.X = spec AA₀ → IsNormalAffineChart AA → F₃.X = spec AA → Function.Injective φ →
    (∀ l (x : AA₀), (x : K₂) ∈ F₂.G.pc l → ((φ x : AA) : K₃) ∈ F₃.G.pc l) →
    (∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {((g : AA₀) : K₂)}) →
    (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {((φ g : AA) : K₃)}) →
    (∀ Q : Ideal AA₀, Q.IsPrime → ∃ (h : AA₀) (e : ℕ) (z : Fin e → AA), h ∉ Q ∧ (h : K₂) ∈ F₂.G.pc 0 ∧
      (∀ k, ∃ l, ((z k : AA) : K₃) ∈ F₃.G.pc l) ∧
      (∀ q : MvPolynomial (Fin e) AA₀, MvPolynomial.eval₂ φ.toRingHom z q = 0 → q = 0) ∧
      ∀ a : AA, ∃ (k : ℕ) (q : MvPolynomial (Fin e) AA₀), φ h ^ k * a = MvPolynomial.eval₂ φ.toRingHom z q) →
    ∃ (_ : Algebra K₂ K₃) (_ : IsScalarTower Λ K₂ K₃),
      (∀ x : AA₀, algebraMap K₂ K₃ (x : K₂) = ((φ x : AA) : K₃)) ∧
      IsSurjectiveOnLocalRings F₂.X F₃.X ∧ IsLocallyProductAffineTorusGraded F₂.G F₃.G F₂.X F₃.X ∧
      (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = pullToExtension F₂.X (pullback F₂.X F₂.π) R)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
