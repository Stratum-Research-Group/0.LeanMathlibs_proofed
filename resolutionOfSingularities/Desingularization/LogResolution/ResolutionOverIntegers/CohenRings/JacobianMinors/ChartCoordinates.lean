import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

noncomputable def coordinateEvalHom {S : EmbeddedPointData.{u} Λ p e t} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j} (ym : EquivariantMapToProductAffineSpace S H) (b : Fin (S.N + 1))
    (yb : Fin (S.N + 1) → ym.η) (A : Subalgebra Λ H.K) (hY : ∀ i, ym.ρ (yb i) ∈ A) (hT : ∀ l, ym.T l ∈ A) :
    MvPolynomial (Fin S.N ⊕ Fin j) Λ →ₐ[Λ] A :=
  MvPolynomial.aeval (Sum.elim (fun i => (⟨ym.ρ (yb (b.succAbove i)), hY _⟩ : A)) (fun l => ⟨ym.T l, hT l⟩))

def ExistsChartContainingCoordinates : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (S : EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ) (H : BundledBoundaryVariety.{u} Λ p t j)
    (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)), IsInductionLevel fd XT j H ym xm C → ∀ (b : Fin (S.N + 1))
    (yb : Fin (S.N + 1) → ym.η), (∀ i, (yb i : S.KY) = S.s i / S.s b) →
    ∀ x ∈ H.F.X, (1 : H.K) ∉ H.F.π x → (∀ i, ym.ρ (yb i) ∈ x) →
    ∃ ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X, x ∈ spec ch.A ∧ (∀ i, ym.ρ (yb i) ∈ ch.A) ∧ ∀ l, ym.T l ∈ ch.A

def LocalFractionOfCoordinateImage : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (S : EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ) (H : BundledBoundaryVariety.{u} Λ p t j)
    (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)), IsInductionLevel fd XT j H ym xm C → ∀ (b : Fin (S.N + 1))
    (yb : Fin (S.N + 1) → ym.η), (∀ i, (yb i : S.KY) = S.s i / S.s b) →
    ∀ (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X) (hY : ∀ i, ym.ρ (yb i) ∈ ch.A) (hT : ∀ l, ym.T l ∈ ch.A),
    ∀ h : ch.A, ∀ q : Ideal ch.A, q.IsPrime → (∏ i, ch.xA i ^ ch.C.α i) ∉ q →
      ∃ G' ∈ (coordinateEvalHom Λ p t ym b yb ch.A hY hT).range, G' ∉ q ∧ G' * h ∈ (coordinateEvalHom Λ p t ym b yb ch.A hY hT).range

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
