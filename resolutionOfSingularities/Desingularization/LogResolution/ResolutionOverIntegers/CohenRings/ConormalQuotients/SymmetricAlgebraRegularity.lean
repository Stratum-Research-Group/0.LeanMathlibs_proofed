import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ConormalProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalDimensionCounts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc IsLocalRing
universe u

noncomputable def monomialParameterFamily {Λ : Type u} [CommRing Λ] {r N m : ℕ} (p : ℕ) (α : Fin r → ℕ) (t : Fin m → Λ)
    (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) : Fin (1 + m) → PresentationRing Λ r N :=
  Fin.append ![(p : PresentationRing Λ r N) - monomialX α * g₀] (fun l => MvPolynomial.C (t l) - monomialX α * h l)

def MonomialParameterFamilyIndepModSq (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] {p₀ : ℕ} [Fact p₀.Prime] [CharP κ p₀]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red s t φ) : Prop :=
  ∀ (r N : ℕ) (α : Fin r → ℕ) (y₀ : Fin N) (y' : Fin m → Fin N),
    Function.Injective (Fin.append ![y₀] y' : Fin (1 + m) → Fin N) →
    ∀ (Q : Ideal (PresentationRing Λ r N)) [Q.IsPrime],
      (∀ k, monomialParameterFamily p₀ α t (MvPolynomial.X (Sum.inr y₀)) (fun l => MvPolynomial.X (Sum.inr (y' l))) k ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun k => algebraMap (PresentationRing Λ r N) (Localization.AtPrime Q)
        (monomialParameterFamily p₀ α t (MvPolynomial.X (Sum.inr y₀)) (fun l => MvPolynomial.X (Sum.inr (y' l))) k))

def ConormalQuotientByIndependentFamilyProjective : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R) (k : ℕ) (F : Fin k → R) (hF : ∀ j, F j ∈ I),
    IsRegularRing R → IsRegularRing (R ⧸ I) →
    (∀ (Q : Ideal R) [Q.IsPrime], I ≤ Q →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => algebraMap R (Localization.AtPrime Q) (F j))) →
    Module.Projective (R ⧸ I)
        (I.Cotangent ⧸ Submodule.span (R ⧸ I) (Set.range fun j => I.toCotangent ⟨F j, hF j⟩)) ∧
      ∃ ψ : I.Cotangent →ₗ[R ⧸ I] (Fin k → R ⧸ I), ∀ j, ψ (I.toCotangent ⟨F j, hF j⟩) = Pi.single j 1

def ExistsGradedIdempotentSplitting : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (r N₀ m' k : ℕ) (M : Type) [AddCommGroup M]
    (w : Fin r ⊕ Fin N₀ → M) (II : Ideal (PresentationRing Λ r N₀)) (FF : Fin k → PresentationRing Λ r N₀) (n : Fin m' → PresentationRing Λ r N₀)
    (d : Fin m' → M) (hFF : ∀ j, FF j ∈ II),
    (∃ G : Set (PresentationRing Λ r N₀), II = Ideal.span G ∧ ∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) →
    (∀ j, MvPolynomial.IsWeightedHomogeneous w (FF j) 0) →
    (∀ j, n j ∈ II ∧ MvPolynomial.IsWeightedHomogeneous w (n j) (d j)) →
    II ≤ Ideal.span (Set.range n) ⊔ II ^ 2 ⊔ Ideal.span (Set.range FF) →
    Module.Projective (PresentationRing Λ r N₀ ⧸ II)
      (II.Cotangent ⧸ Submodule.span (PresentationRing Λ r N₀ ⧸ II) (Set.range fun j => II.toCotangent ⟨FF j, hFF j⟩)) →
    ∃ E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀),
      (∀ i j, MvPolynomial.IsWeightedHomogeneous w (E i j) (d j - d i)) ∧
      (∀ i j, (E * E - E) i j ∈ II ^ 2) ∧
      (∀ j, ∑ i, E i j * n i - n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF)) ∧
      (∀ c : Fin m' → PresentationRing Λ r N₀, ∑ j, c j * n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF) → ∀ i, ∑ j, E i j * c j ∈ II)

def SymmetricAlgebraIdealGeneration : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] (r N₀ m' k : ℕ) (II : Ideal (PresentationRing Λ r N₀)) (FF : Fin k → PresentationRing Λ r N₀)
    (n : Fin m' → PresentationRing Λ r N₀) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)),
    (∀ j, FF j ∈ II) → (∀ j, n j ∈ II) → II ≤ Ideal.span (Set.range n) ⊔ II ^ 2 ⊔ Ideal.span (Set.range FF) →
    (∀ i j, (E * E - E) i j ∈ II ^ 2) → (∀ j, ∑ i, E i j * n i - n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF)) →
    (∀ j, symGenerator n E j ∈ symmetricAlgebraIdeal II E) ∧ (∀ j, symInclusion (m' := m') (FF j) ∈ symmetricAlgebraIdeal II E) ∧
    symmetricAlgebraIdeal II E ≤ Ideal.span (Set.range (symGenerator n E) ∪ Set.range fun j => symInclusion (m' := m') (FF j)) ⊔
      symmetricAlgebraIdeal II E ^ 2

def GradedNakayama : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (r N : ℕ) (M : Type) [AddCommGroup M] (w : Fin r ⊕ Fin N → M)
    (I J : Ideal (PresentationRing Λ r N)),
    (∃ G : Set (PresentationRing Λ r N), I = Ideal.span G ∧ ∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) →
    (∃ G : Set (PresentationRing Λ r N), J = Ideal.span G ∧ ∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) →
    J ≤ I → I ≤ J ⊔ I ^ 2 →
    ∃ δ, MvPolynomial.IsWeightedHomogeneous w δ 0 ∧ δ - 1 ∈ I ∧ ∀ x ∈ I, δ * x ∈ J

def SymmetricAlgebraFamilyIndepModSq : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] (r N₀ m' k : ℕ) (II : Ideal (PresentationRing Λ r N₀)) (FF : Fin k → PresentationRing Λ r N₀)
    (n : Fin m' → PresentationRing Λ r N₀) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)),
    IsRegularRing (PresentationRing Λ r N₀) → IsRegularRing (PresentationRing Λ r N₀ ⧸ II) → II.IsPrime →
    (∀ j, FF j ∈ II) → (∀ j, n j ∈ II) → II ≤ Ideal.span (Set.range n) ⊔ II ^ 2 ⊔ Ideal.span (Set.range FF) →
    (∀ (Q : Ideal (PresentationRing Λ r N₀)) [Q.IsPrime], II ≤ Q →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j => algebraMap _ (Localization.AtPrime Q) (FF j))) →
    (∀ i j, (E * E - E) i j ∈ II ^ 2) → (∀ j, ∑ i, E i j * n i - n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF)) →
    (∀ c : Fin m' → PresentationRing Λ r N₀, ∑ j, c j * n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF) → ∀ i, ∑ j, E i j * c j ∈ II) →
    ∀ (𝔔 : Ideal (PresentationRing Λ r (N₀ + m'))) [𝔔.IsPrime], symmetricAlgebraIdeal II E ≤ 𝔔 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CotangentIndependence.IndependentInCotangentSpace (fun j : Fin (k + m') => algebraMap _ (Localization.AtPrime 𝔔)
        (Fin.append (fun i => symInclusion (m' := m') (FF i)) (symGenerator n E) j))

def RegularQuotientOfStrictNormalCrossings (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (AA₀ : Subalgebra Λ K) (π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K) {r : ℕ}
    (α : Fin r → ℕ) (X : Fin r → AA₀),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA₀ → (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AA₀, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π R) →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AA₀, π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {∏ i, (X i : K) ^ α i}) → (∀ i, 1 ≤ α i) →
    (∀ i, (Ideal.span {X i} : Ideal AA₀).IsPrime) → (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA₀) → i = i') →
    ∀ I : Finset (Fin r), I.Nonempty → IsRegularRing (AA₀ ⧸ Ideal.span (X '' (I : Set (Fin r))))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
