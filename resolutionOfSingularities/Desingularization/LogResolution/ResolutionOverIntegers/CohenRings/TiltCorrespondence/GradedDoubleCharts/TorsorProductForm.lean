import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def TorsorProductFormOverChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₁ : Type u) [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] (K₂ : Type u) [Field K₂] [Algebra K₁ K₂]
    [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₂] (jj r N : ℕ) (F₁ : EquivariantBoundaryVariety Λ K₁ jj)
    (A₁ : Subalgebra Λ K₁) (E : Fin r → Subalgebra Λ K₁) (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁)
    (x : Fin N → Fin r → K₁) (lam : Fin r → K₂) (AA₀ : Subalgebra Λ K₂) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)),
    F₁.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₁ t → IsTorsorConstruction F₁ A₁ E α B x lam AA₀ F₂ →
    ∀ R₂ ∈ F₂.X, (1 : K₂) ∉ pullback F₂.X F₂.π R₂ →
      ∀ (zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X) (R₁ : Subalgebra Λ K₁),
        IsHomogeneousZariskiChart F₁ zc₁ → R₁ ∈ spec zc₁.A → Dominates (comapBase R₂) R₁ →
        ∃ (a : K₁) (la : Fin jj → ℤ) (zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X),
          a ∈ A₁ ∧ a ∈ F₁.G.pc la ∧ a ≠ 0 ∧ R₁ ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) ∧ R₂ ∈ spec zc₂.A ∧ IsHomogeneousZariskiChart F₂ zc₂ ∧
          zc₂.A = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse AA₀ (algebraMap K₁ K₂ a) ∧
          IsTorsorProductChartOver F₁ F₂ (extendWeight jj r) (torusWeight jj r) lam α zc₁ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) zc₂

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
