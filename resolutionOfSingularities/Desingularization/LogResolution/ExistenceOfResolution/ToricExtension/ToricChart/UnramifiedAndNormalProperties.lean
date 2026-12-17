import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedAndNormalProperties
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ExistsToroidalChartOfUnramified : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (A : Subalgebra k K)
  (P : Ideal A) [P.IsPrime] (S : Set K) (p : ℕ) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
  (α : Fin r → ℤ) (y : Fin c → K),
  p.Prime → ¬ IsUnit (p : k) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p → A.FG → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A → S.Finite → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn A π S → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q α →
  (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A) → (∀ i, y i ∈ A) →
  π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α} → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) → (p : K) ∈ π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) →
  ((r + c : ℕ) : Cardinal.{u}) = Algebra.trdeg k K + 1 →
  ∀ Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c →+* A, (∀ a : k, Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a) = algebraMap k A a) →
    (∀ q : Q, (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ)) → (∀ i, (Φ (MvPolynomial.X i) : K) = y i) →
    @Algebra.IsUnramifiedAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A _ _ Φ.toAlgebra P _ →
    ∃ s ∈ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) s ∧ (∃ T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s) Q e α, ∀ i, ∃ j, T.y j = y i) ∧
      ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s), π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.NormalOfToroidalChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal A

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedAndNormalProperties
