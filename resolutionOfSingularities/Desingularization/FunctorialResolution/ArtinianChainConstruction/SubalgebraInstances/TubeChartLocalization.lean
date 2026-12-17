import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.LocalUniformization.PerfectBaseField
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.TubeChartLocalization
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

section

abbrev _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.distribMulActionSubalgebra {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (B : Subalgebra R S) :
    DistribMulAction B B := inferInstance

abbrev _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.algebraSubalgebraAway {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (B : Subalgebra R S) (x : B) :
    Algebra B (Localization.Away x) := inferInstance

end

attribute [local instance 5000] _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.distribMulActionSubalgebra _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.algebraSubalgebraAway

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsLocalizeToTubeCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K], Algebra.FiniteType k A → IsReduced A →
    ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ) [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m)
    (T6 : S.TubeCover) (s : Finset ℕ) (e : ℕ → K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    ∀ j₀ ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e,
      let R := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀
      let toR : Q.bigradedAlgebra →+* R := (algebraMap (Q.Chart h₁ h₂) R).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
      ∀ 𝔭 : Ideal R, 𝔭.IsPrime → algebraMap (Q.Chart h₁ h₂) R (Q.chartParameter h₁ h₂) ∈ 𝔭 →
      ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (w₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj w₁ w₂
        ∃ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) (_ : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) (u : R)
          (u₁ : TA.embeddingData.fittingChartAt g Jm) (Φ : Localization.Away u ≃+* Localization.Away u₁),
          u ∉ 𝔭 ∧
          (∀ x : Q.bigradedAlgebra, Φ (algebraMap R (Localization.Away u) (toR x)) =
            algebraMap (TA.embeddingData.fittingChartAt g Jm) (Localization.Away u₁)
              (algebraMap (Q.Chart w₁ w₂) (TA.embeddingData.fittingChartAt g Jm) (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) x))) ∧
          Φ (algebraMap R (Localization.Away u) (algebraMap (Q.Chart h₁ h₂) R (Q.chartParameter h₁ h₂))) =
            algebraMap (TA.embeddingData.fittingChartAt g Jm) (Localization.Away u₁) (algebraMap (Q.Chart w₁ w₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.TubeChartLocalization
