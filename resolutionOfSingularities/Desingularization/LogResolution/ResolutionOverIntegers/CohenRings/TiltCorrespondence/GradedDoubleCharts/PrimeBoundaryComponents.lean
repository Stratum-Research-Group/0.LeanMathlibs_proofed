import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def BoundaryComponentsPrime (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K K₁ K₂ K₃ : Type u) [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁] [Algebra Λ K₂]
    [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
    [IsScalarTower Λ K₂ K₃] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] [FaithfulSMul Λ K₃] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)) (AA₀ : Subalgebra Λ K₂)
    (α : Fin r → ℕ) (X : Fin r → AA₀) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (AA : Subalgebra Λ K₃) (Xa : Fin r → AA)
    (Kb : Type u) [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb] (Fb : EquivariantBoundaryVariety κ Kb (jj + r)) (AAb : Subalgebra κ Kb)
    (Xb : Fin r → AAb) (eκ : AA ⧸ Ideal.span {∏ i, Xa i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
    IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA →
    (∀ i, ((Xa i : AA) : K₃) = algebraMap K₂ K₃ (X i : K₂)) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb → Fb.X = spec AAb → Fb.p = p → Fb.G.IsHomogeneous AAb →
    (∀ R ∈ Fb.X, IsStrictNormalCrossingsPrincipal (pullback Fb.X Fb.π) R) →
    (∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {∏ i, ((Xb i : AAb) : Kb) ^ α i}) →
    (∀ i, ((Xb i : AAb) : Kb) ∈ Fb.G.pc (torusWeight jj r i)) →
    (∃ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R) →
    (∀ i, eκ (Ideal.Quotient.mk _ (Xa i)) = Ideal.Quotient.mk _ (Xb i)) →
    (∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c))) →
    (∀ (g : Fin (jj + r) → ℤ) (a : AA), (a : K₃) ∈ F₃.G.pc g →
      ∃ b : AAb, (b : Kb) ∈ Fb.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) →
    (∀ (g : Fin (jj + r) → ℤ) (b : AAb), (b : Kb) ∈ Fb.G.pc g →
      ∃ a : AA, (a : K₃) ∈ F₃.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) →
    ∀ i, (Ideal.span {Xa i} : Ideal AA).IsPrime ∧ (Ideal.span {Xb i} : Ideal AAb).IsPrime

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
