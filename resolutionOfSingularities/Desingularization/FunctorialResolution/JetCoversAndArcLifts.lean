import Desingularization.FunctorialResolution.TowerSetupByDimension
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.JetTubes.GenericGroupPoint
import Desingularization.FunctorialResolution.JetTubes.CharacterGradings.DiagonalRepresentations
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

def JetCoverConditions (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    {ι Λ : Type} [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) : Prop :=
  Desingularization.FunctorialResolution.VectorExtensionGroup.IsRationalAction (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) ∧
  Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh ∧
  (∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) ∧ (∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (Ach i)) ∧
  (∀ i v, S.ambientCoordinate v ∈ Ach i) ∧
  S.EquivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) F Ach ci cj hh J ∧
  (∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R) ∧ 1 ≤ d ∧
  TubeChartLiftCondition S T6 Ach J k₀ d ∧ TubeChartIdealCondition S T6 Ach J k₀ d ∧
  (∀ hco : ∀ i v, S.ambientCoordinate v ∈ Ach i, S.SupNormsCoherent Ach hco J)

def ArcsLiftToCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
      (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
      let TA := T6.chart i j a' b' hi hj h₁ h₂
      ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
        let A₁ := TA.embeddingData.fittingChartAt g Jm
        letI : Algebra k A₁ := ((algebraMap (Q.Chart h₁ h₂) A₁).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
        ∀ JS : Ideal A₁, (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter) ^ (k₀ * d) ∈ JS →
          (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
            ∀ (η : A₁ →ₐ[k] HahnRing κ), 0 < hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) →
              hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) < 1 →
              ∀ P : Q.FibrePoint (HahnRing κ),
                (∀ s : Q.bigradedAlgebra, P.eval s = η (algebraMap (Q.Chart h₁ h₂) A₁ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s))) →
                ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                  (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                    y ⟨_, hv⟩ = S.basePointCoordinates P (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) v) ∧
                  setNorm η (↑JS : Set A₁) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) →
          NormalizedBlowupRegularOver JS (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)

end

end Desingularization.FunctorialResolution
