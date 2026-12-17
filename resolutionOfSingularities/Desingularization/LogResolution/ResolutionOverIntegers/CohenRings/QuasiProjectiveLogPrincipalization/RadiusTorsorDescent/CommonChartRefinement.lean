import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianIdealConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ)
  (t : Fin m → Λ) (φ : Λ →+* Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def ExistsCommonChartRefinement : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  MonicPolynomialsHaveRoots Vp → ∀ (W T Ua Ub : PointSpace Λ K), IsSncInvariantOpen F W → IsSncInvariantOpen F T → IsSncInvariantOpen F Ua →
    IsSncInvariantOpen F Ub → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W T → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver T Ua → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver T Ub →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ (ca : ZariskiChart p (frameBoundaryIdeal F) Ua) (cb : ZariskiChart p (frameBoundaryIdeal F) Ub),
      (∀ a ∈ ca.A, a ∈ P.R ∧ P.seminorm a ≤ 1) → (∀ a ∈ cb.A, a ∈ P.R ∧ P.seminorm a ≤ 1) →
      ∃ (c'' : ZariskiChart p (frameBoundaryIdeal F) T) (_ : ca.n = c''.n) (_ : cb.n = c''.n) (La : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p ca.C c''.C)
        (Lb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p cb.C c''.C) (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O),
        ca.A ≤ c''.A ∧ (∀ (a : K) (ha : a ∈ ca.A) (ha' : a ∈ c''.A) (s : ca.S), Ideal.Quotient.mk _ s = ca.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (La.Φ s) = c''.fch.ι ⟨a, ha'⟩) ∧
        cb.A ≤ c''.A ∧ (∀ (a : K) (ha : a ∈ cb.A) (ha' : a ∈ c''.A) (s : cb.S), Ideal.Quotient.mk _ s = cb.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (Lb.Φ s) = c''.fch.ι ⟨a, ha'⟩) ∧
        IsChartLift c'' (AlgHom.id Λ K) P j'' τ''

def JacobianNormMulOfLogLiftComp : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (U U' U'' : PointSpace Λ K) (c : ZariskiChart p (frameBoundaryIdeal F) U) (c' : ZariskiChart p (frameBoundaryIdeal F) U')
    (c'' : ZariskiChart p (frameBoundaryIdeal F) U'') (h : c.n = c'.n) (h' : c'.n = c''.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
    (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C),
    c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) →
    c'.A ≤ c''.A → (∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (M.Φ s) = c''.fch.ι ⟨a, ha'⟩) →
    ∃ N : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C, N.Φ = M.Φ.comp L.Φ ∧
      ∀ (D : c'.S) (D' D'' : c''.S) (P : UntiltPoint Vp Λ K t) (j'' : c''.S →+* WittVector p O) (τ'' : Fin c''.n → O),
        IsJacobianElement Vp c c' h L D → IsJacobianElement Vp c' c'' h' M D' → IsJacobianElement Vp c c'' (h.trans h') N D'' →
        IsChartLift c'' (AlgHom.id Λ K) P j'' τ'' →
        (untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D'') : ℝ) =
          untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' (M.Φ D)) * untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D')

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
