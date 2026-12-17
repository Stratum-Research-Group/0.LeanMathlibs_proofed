import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
section
section
open IsLocalRing
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom {S' B : Type u} [CommRing S'] [CommRing B] [IsLocalRing B] (a : S') (z : Ideal S') (ψ : S' →+* B) : Prop :=
  ψ a = 0 ∧ (∀ b : B, ∃ y m : S', m ∉ z ∧ ψ m * b = ψ y) ∧ (∀ m, m ∉ z → IsUnit (ψ m)) ∧
  (∀ y, ψ y ∈ maximalIdeal B ↔ y ∈ z) ∧ (∀ y, ψ y = 0 ↔ ∃ m, m ∉ z ∧ m * y ∈ Ideal.span {a})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring {R S' B : Type u} [CommRing R] [CommRing S'] [CommRing B] (φ : R →+* B) (ψ : S' →+* B) : Subring B :=
  Subring.closure (Set.range φ ∪ Set.range ψ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K) {B LL : Type u} [CommRing B]
    [Field LL] [Algebra B LL] (ιK : K →+* LL) (φ : R →+* B) : Prop :=
  (∀ x : R, algebraMap B LL (φ x) = ιK x) ∧ ∀ x : R, IsUnit (φ x) → IsUnit x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver {R S' B : Type u} [CommRing R] [IsLocalRing R] [CommRing S'] [CommRing B] [IsLocalRing B]
    (φ : R →+* B) (ψ : S' →+* B) : Prop :=
  ∀ Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ), Q.IsPrime →
    (∀ x : R, (⟨φ x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ Q ↔ x ∈ maximalIdeal R) →
    ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, b ∈ Q ↔ (b : B) ∈ maximalIdeal B

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.HasDistinctCoordinateContractions {R S' B : Type u} [CommRing R] [CommRing S'] [CommRing B] {n : ℕ} (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (φ : R →+* B) (ψ : S' →+* B) : Prop :=
  ∀ l ∈ C'.xs, ∀ l' ∈ C'.xs, (Ideal.span {ψ (C'.coord l)}).comap φ = (Ideal.span {ψ (C'.coord l')}).comap φ → l = l'

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
