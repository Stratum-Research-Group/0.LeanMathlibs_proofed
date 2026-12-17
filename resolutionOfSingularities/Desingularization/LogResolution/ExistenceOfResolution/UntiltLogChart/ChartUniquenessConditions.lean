import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
section

open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartLiftsUniquely (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (B : Type u) [CommRing B] (I : Ideal B), IsAdicComplete I B →
    ∀ (φ : MvPolynomial (Fin n) ℤ →+* B) (η₀ : S →+* B ⧸ I),
      η₀.comp C.τ = (Ideal.Quotient.mk I).comp φ →
      ∃! η : S →+* B, η.comp C.τ = φ ∧ (Ideal.Quotient.mk I).comp η = η₀

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartMapUniqueness (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ξ : WittVector p O) (η η' : S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ →
    (∀ i, η (C.coord i) = η' (C.coord i)) → (∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η s - η' s) < 1) → η = η'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistFunctoriality (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] :
    Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j' jQ : S' →+* WittVector p O)
    (τ' τQ : Fin n' → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' jQ τQ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' jQ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j' jQ < 1 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j'.comp L.Φ) (jQ.comp L.Φ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j'.comp L.Φ) (jQ.comp L.Φ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j' jQ

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
