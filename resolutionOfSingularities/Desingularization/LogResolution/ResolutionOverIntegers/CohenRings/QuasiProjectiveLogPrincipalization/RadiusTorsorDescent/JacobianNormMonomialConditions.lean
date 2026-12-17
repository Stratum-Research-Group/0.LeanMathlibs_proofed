import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianIdealConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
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

def JacobianNormMonomialNearPoint : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t F →
    FrobeniusLiftBase Λ p κ red s t φ → F.p = p → ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V →
    IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∀ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S)
      (R' : Subalgebra Λ K), R' ∈ W → R' ∈ spec c'.A → (1 : K) ∉ frameBoundaryIdeal F R' → c.A ≤ c'.A →
      (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) → IsJacobianElement Vp c c' h L D →
      ∃ a ∈ c'.A, ∃ b ∈ c'.A, IsUnitIn R' b ∧ a ∈ boundaryMonoid (frameBoundaryIdeal F) R' ∧
        ∀ R'' ∈ spec c'.A, IsUnitIn R'' b → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R'' →
          ∀ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
          IsChartLift c' (AlgHom.id Λ K) P j' τ' → (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ) = P.seminorm a

def JacobianIdealGeneratorWithNormExists : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V →
    ∃ Jc, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F W Jc ∧ (F.p = p → ∀ R' ∈ W, (1 : K) ∉ frameBoundaryIdeal F R' →
      ∃ (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S),
        R' ∈ spec c'.A ∧ c.A ≤ c'.A ∧
        (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
          Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) ∧
        IsJacobianElement Vp c c' h L D ∧
        ∃ a : c'.A, (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R' → ∀ (j' : c'.S →+* WittVector p O)
            (τ' : Fin c'.n → O), IsChartLift c' (AlgHom.id Λ K) P j' τ' →
            (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ) = P.seminorm ((a : c'.A) : K)) ∧
          Jc R' = spanIn R' {((a : c'.A) : K)})

def JacobianIdealOfChartIndependence : Prop :=
  MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t F →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → (∀ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt F.π R) →
    JacobianNormIndependentOfCharts Vp t F → JacobianIdealGeneratorWithNormExists Vp κ red s t φ F
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianNormMonomialNearPointAtAllTowerLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)),
      JacobianNormMonomialNearPoint (Vp := V) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) (T.X' i).F

def JacobianIdealOfChartIndependenceAtAllTowerLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
    (∀ R ∈ B.F.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt B.F.π R) → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)),
      JacobianIdealOfChartIndependence (Vp := V) (κ := κ) (red := red) (s := s) (t := t) (φ := φ) (T.X' i).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
