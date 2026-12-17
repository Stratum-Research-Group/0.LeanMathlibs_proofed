import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorsorProductForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LogCoordinateMatching
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

noncomputable def localEquation {p : ℕ} {π : IdealSheaf Λ K₁} {U : PointSpace Λ K₁} (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {r : ℕ}
    {I : Finset (Fin r)} {J : Finset (Fin zc.n)} (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (i : Fin r) : K₁ :=
  if hi : i ∈ I then coordinateValue zc (μ ⟨i, hi⟩).1 else 1

noncomputable def fiberCoordinate {p : ℕ} {π : IdealSheaf Λ K₁} {U : PointSpace Λ K₁} (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {r : ℕ}
    {I : Finset (Fin r)} {J : Finset (Fin zc.n)} (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (X : Fin r → K₂) (i : Fin r) : K₂ :=
  if hi : i ∈ I then X i / algebraMap K₁ K₂ (coordinateValue zc (μ ⟨i, hi⟩).1) else X i

end

variable {p : ℕ} [Fact p.Prime]

def BoundaryCoordinatesMatchLocally (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj r N : ℕ) (F₁ : EquivariantBoundaryVariety Λ K₁ jj)
    (A₁ : Subalgebra Λ K₁) (E : Fin r → Subalgebra Λ K₁) (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁)
    (x : Fin N → Fin r → K₁),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ → F₁.X = spec A₁ → (∀ R ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R) →
    IsBoundaryDivisorData F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B x →
    ∀ (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (R₁ : Subalgebra Λ K₁),
      IsHomogeneousZariskiChart F₁ zc₁ → R₁ ∈ spec zc₁.A →
      ∃ (a : K₁) (la : Fin jj → ℤ) (I : Finset (Fin r)) (J : Finset (Fin zc₁.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}),
        a ∈ A₁ ∧ a ∈ F₁.G.pc la ∧ a ≠ 0 ∧ R₁ ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) ∧ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) ⊆ spec zc₁.A ∧
        J ⊆ zc₁.C.xs ∧ (∀ l ∈ zc₁.C.xs, l ∉ J → coordinateValue zc₁ l ≠ 0 ∧ (coordinateValue zc₁ l)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) ∧
        (∀ i (hi : i ∈ I), zc₁.C.α (μ ⟨i, hi⟩).1 = α i) ∧
        IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) (localEquation zc₁ μ)

def BoundaryCoordinatesMatchAtPoint (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (jj r N : ℕ) (F₁ : EquivariantBoundaryVariety Λ K₁ jj)
    (A₁ : Subalgebra Λ K₁) (E : Fin r → Subalgebra Λ K₁) (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁)
    (x : Fin N → Fin r → K₁),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁ → F₁.X = spec A₁ → IsBoundaryDivisorData F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B x →
    ∀ (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (R₁ : Subalgebra Λ K₁) (c : Fin N),
      R₁ ∈ spec zc₁.A → R₁ ∈ spec (B c) →
      ∃ (I : Finset (Fin r)) (J : Finset (Fin zc₁.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}),
        J ⊆ zc₁.C.xs ∧ (∀ l ∈ zc₁.C.xs, l ∉ J → IsUnitIn R₁ (coordinateValue zc₁ l)) ∧
        (∀ i (hi : i ∈ I), zc₁.C.α (μ ⟨i, hi⟩).1 = α i) ∧
        (∀ i (hi : i ∈ I), ∃ u, IsUnitIn R₁ u ∧ coordinateValue zc₁ (μ ⟨i, hi⟩).1 = u * x c i) ∧ (∀ i ∉ I, IsUnitIn R₁ (x c i))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
