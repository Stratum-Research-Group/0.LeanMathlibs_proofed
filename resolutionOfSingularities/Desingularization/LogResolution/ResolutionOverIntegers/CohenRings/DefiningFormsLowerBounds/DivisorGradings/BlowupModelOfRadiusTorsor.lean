import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable {Λ : Type u} [CommRing Λ]

noncomputable def compositeResidueMap {L K' M : Type u} [Field L] [Algebra Λ L] [Field K'] [Algebra Λ K'] [Field M] [Algebra Λ M]
    {η ξ : Subalgebra Λ L} (h : ξ ≤ η) (ρ : η →ₐ[Λ] K') (ρX : imageInResidueField η ρ ξ →ₐ[Λ] M) : ξ →ₐ[Λ] M :=
  ρX.comp ((ρ.comp (Subalgebra.inclusion h)).codRestrict (imageInResidueField η ρ ξ)
    (fun x => ⟨⟨(x : L), h x.2⟩, x.2, rfl⟩))

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def NormalizedStrictTransformEqBlowup : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (L M : Type u) [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field M] [Algebra Λ M] [FaithfulSMul Λ M]
    (V : PointSpace Λ L) (J : IdealSheaf Λ L) (ξ : Subalgebra Λ L) (ρ : ξ →ₐ[Λ] M),
    IsNormalVariety V → IsCoherentIdeal V J → ξ ∈ V → (1 : L) ∈ radicalIn ξ (J ξ) → Function.Surjective ρ →
    (∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) →
    normalizedClosure (normalizedBlowup V J) ξ ρ = normalizedBlowup (normalizedClosure V ξ ρ) (pullbackAlong V ξ ρ J)

def RadiusTorsorInBlowupModel : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K₂ : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
    [Algebra K K₂] [IsScalarTower Λ K K₂] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (r₀ : ℕ) (T : K₂)
    (J : IdealSheaf Λ K) (V : PointSpace Λ K),
    IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂ → RadiusTorsorHypotheses F F.X F.π unitIdeal → 0 < r₀ →
    F.IsAdmissibleIdeal F.X J → IsOpenSubspace V (normalizedBlowup F.X J) → F.G.IsCoveredByHomogeneousCharts V →
    F₂.IsAdmissibleIdeal F₂.X (pullToExtension F.X J) ∧
      radiusTorsorOfIdeals F.G V (pullback F.X F.π) unitIdeal r₀ T ⊆ normalizedBlowup F₂.X (pullToExtension F.X J) ∧
      F₂.G.IsCoveredByHomogeneousCharts (radiusTorsorOfIdeals F.G V (pullback F.X F.π) unitIdeal r₀ T)

def NormalizedClosureInRadiusTorsor : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  (D.XT.FX D.j).G.IsCoveredByHomogeneousCharts (normalizedClosure D.H.F.X D.xm.η D.xm.ρ) ∧
  normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap ⊆ radiusTorsorOfIdeals (D.XT.FX D.j).G (normalizedClosure D.H.F.X D.xm.η D.xm.ρ)
      (pullback (D.XT.FX D.j).X (D.XT.FX D.j).π) unitIdeal D.S.radiusExponent (D.XT.T D.j) ∧
  (D.XT.FX (D.j + 1)).G.IsCoveredByHomogeneousCharts (normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap) ∧
  (normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap).Nonempty

def PullbackFormIdealIsAdmissible : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  (D.XT.FX (D.j + 1)).IsAdmissibleIdeal (normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap) (pullbackAlong D.Hp.F.X P.ξ P.fiberResidueMap D.JJ)

def ResidueMapsPreserveWeights : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  (∀ l (x : D.xm.η), (x : D.H.K) ∈ D.H.F.G.pc l → D.xm.ρ x ∈ (D.XT.FX D.j).G.pc l) ∧
  (∀ l (x : P.ξ), (x : D.Hp.K) ∈ D.Hp.F.G.pc l → P.fiberResidueMap x ∈ (D.XT.FX (D.j + 1)).G.pc l)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
