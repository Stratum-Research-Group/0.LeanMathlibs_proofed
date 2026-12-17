import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ)
  (t : Fin m → Λ) (φ : Λ →+* Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def IsJacobianElement {π : IdealSheaf Λ K} {V W : PointSpace Λ K} (c : ZariskiChart p π V) (c' : ZariskiChart p π W) (h : c.n = c'.n)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S) : Prop :=
  ∀ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O) (J' : c'.S →+* MvPowerSeries (Fin c'.n) (WittVector p O))
    (E : Fin c.n → MvPowerSeries (Fin c'.n) (WittVector p O)),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c'.C j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c'.C j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
    (∀ i, J' (L.Φ (c.C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (c.C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (c.C.logFactor i))) * E i) →
    StablePrincipalization.jacobianDet h E = j' D

def ChartPairWithLogLiftExists [FaithfulSMul Λ K] : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V →
    IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W,
      ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (_ : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C)
        (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
        c.A ≤ c'.A ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧
        IsChartLift c' (AlgHom.id Λ K) P j' τ'

def JacobianIdealWithNormExists [FaithfulSMul Λ K] : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  MonicPolynomialsHaveRoots Vp → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∃ Jc, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F W Jc ∧ ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V)
      (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S)
      (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      c.A ≤ c'.A → (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) → IsJacobianElement Vp c c' h L D →
      IsChartLift c' (AlgHom.id Λ K) P j' τ' → untiltIdealNorm W Jc P = (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ)
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def LogCoordinatesMonomialUnderDomination : Prop :=
  ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (R R' : Subalgebra Λ K),
      R ∈ spec c.A → R' ∈ spec c'.A → R' ∈ W → Dominates R' R → (1 : K) ∉ frameBoundaryIdeal F R' →
      ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
        ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * w
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianIdealWithNormExistsAtAllTowerLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, ∀ [FaithfulSMul Λ (T.Kf i)],
      JacobianIdealWithNormExists (Vp := V) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) (T.X' i).F

def LogCoordinatesMonomialAtAllTowerLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, ∀ [FaithfulSMul Λ (T.Kf i)], LogCoordinatesMonomialUnderDomination (p := p) (T.X' i).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
