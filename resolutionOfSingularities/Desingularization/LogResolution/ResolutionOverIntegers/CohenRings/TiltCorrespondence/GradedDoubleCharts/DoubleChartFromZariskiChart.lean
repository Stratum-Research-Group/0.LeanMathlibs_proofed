import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartsOverBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.FromZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected HasHomogeneousPrincipalNeighbourhoods adjoinInverse)

universe u
variable {p : ℕ} [Fact p.Prime]

def ExistsBaseDoubleChartFromZariskiChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (Kb : Type u) [Field Kb] [Algebra κ Kb]
    [FaithfulSMul κ Kb] (jj r : ℕ) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (Fb : EquivariantBoundaryVariety κ Kb (jj + r)) (AA : Subalgebra Λ K₃)
    (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
    IsTiltedAffinePair (p := p) red t F₃ Fb AA AAb α X Xb eκ →
    ∀ zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X, IsHomogeneousZariskiChart F₃ zh →
    (∃ e' : Fin r ↪ Fin zh.n, zh.C.xs = Finset.univ.map e' ∧
        ∀ i, ((zh.xA (e' i) : zh.A) : K₃) = ((X i : AA) : K₃) ∧ zh.C.α (e' i) = α i) →
    ∀ (g : AA) (hb : AAb) (l : Fin (jj + r) → ℤ), (g : K₃) ∈ F₃.G.pc l → (hb : Kb) ∈ Fb.G.pc l →
    (g : K₃) ≠ 0 → (hb : Kb) ≠ 0 → eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb →
    (zh.A : Set K₃) ⊆ adjoinInverse AA (g : K₃) →
    ∃ D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb, IsDoubleChartOverBasicOpen F₃ Fb AA AAb α X Xb eκ g hb D ∧ D.IsFromZariskiChart zh

def ExistsGradedDoubleChartFromZariskiChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (Kb : Type u) [Field Kb] [Algebra κ Kb]
    [FaithfulSMul κ Kb] (jj r : ℕ) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)) (Fb : EquivariantBoundaryVariety κ Kb (jj + r)) (AA : Subalgebra Λ K₃)
    (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
    IsTiltedAffinePair (p := p) red t F₃ Fb AA AAb α X Xb eκ →
    ∀ zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X, IsHomogeneousZariskiChart F₃ zh →
    (∃ e' : Fin r ↪ Fin zh.n, zh.C.xs = Finset.univ.map e' ∧
        ∀ i, ((zh.xA (e' i) : zh.A) : K₃) = ((X i : AA) : K₃) ∧ zh.C.α (e' i) = α i) →
    ∀ (g : AA) (hb : AAb) (l : Fin (jj + r) → ℤ), (g : K₃) ∈ F₃.G.pc l → (hb : Kb) ∈ Fb.G.pc l →
    (g : K₃) ≠ 0 → (hb : Kb) ≠ 0 → eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb →
    (zh.A : Set K₃) ⊆ adjoinInverse AA (g : K₃) →
    (∃ R ∈ spec (adjoinInverse AA (g : K₃)), (1 : K₃) ∉ pullback F₃.X F₃.π R) →
    ∃ D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb, (D.IsFromZariskiChart zh ∧ zh.A ≤ D.R) ∧ IsGradedDoubleChartOfTilt F₃ Fb AA AAb α X Xb eκ D ∧
      spec D.R ⊆ spec (adjoinInverse AA (g : K₃)) ∧ spec D.Rb ⊆ spec (adjoinInverse AAb (hb : Kb)) ∧
      (∀ R ∈ spec (adjoinInverse AA (g : K₃)), (1 : K₃) ∉ pullback F₃.X F₃.π R → R ∈ spec D.R) ∧
      (∀ Rb ∈ spec (adjoinInverse AAb (hb : Kb)), (1 : Kb) ∉ pullback Fb.X Fb.π Rb → Rb ∈ spec D.Rb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
