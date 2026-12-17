import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (j : S →+* WittVector p O) : Prop :=
  WittVector.constantCoeff.comp j = τ ∧ ∀ i, j (C.coord i) = WittVector.teichmuller p (τ (C.coord i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ τ' : S →+* O) : Prop := ∀ s, V.v (τ' s - τ s) < 1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ τ' : S →+* O) : ℝ≥0 :=
  Finset.univ.sup fun i => V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUniqueTeichmullerLift (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O), ∃! j : S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftIsPointLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (j : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j (fun i => τ (C.coord i)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j jτ : S →+* WittVector p O) (τ₀ : Fin n → O) (τ : S →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jτ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ j ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ σ : Fin n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
    (∀ i, j (C.coord i) - WittVector.teichmuller p (σ i) ∈ Ideal.span {j (C.equation p)}) →
    ∃ τ : S →+* O, (∀ i, τ (C.coord i) = σ i) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ ∧
      ∀ jτ : S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
        Ideal.span {jτ (C.equation p)} = Ideal.span {j (C.equation p)} ∧ ∀ s, j s - jτ s ∈ Ideal.span {j (C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O) (τ τ' : S →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j' τ' →
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' < 1)) ∧
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 →
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j') (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)) = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ') (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ)))

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
