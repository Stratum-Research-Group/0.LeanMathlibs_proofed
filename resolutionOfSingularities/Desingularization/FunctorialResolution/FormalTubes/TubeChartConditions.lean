import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

def TubeChartLiftCondition (S : JetSetup k A K Q q m) (T6 : S.TubeCover) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) : Prop :=
  ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj h₁ h₂
        ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
          let B₁ := TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm
          letI : Algebra k B₁ := ((algebraMap (S.TubeRing i j) B₁).comp (algebraMap k (S.TubeRing i j))).toAlgebra
          letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
            ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
          let toB2 : S.TubeRing i j →+* Localization.Away (S.frameDeterminant B₁) :=
            (algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) B₁))
          let vZ : S.FrameVariables → Localization.Away (S.frameDeterminant B₁) := fun z =>
            algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁)) (MvPolynomial.X z)
          ∃ JB : Ideal (Localization.Away (S.frameDeterminant B₁)),
            toB2 TA.embeddingData.parameter ^ (k₀ * d) ∈ JB ∧ RegularOverParameter JB (toB2 TA.embeddingData.parameter) ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (ξ : Localization.Away (S.frameDeterminant B₁) →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ (toB2 TA.embeddingData.parameter)) →
                hahnNorm (ξ (toB2 TA.embeddingData.parameter)) < 1 →
                ∀ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
                  (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
                    ξ (toB2 (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
                  (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (vZ (Sum.inl (i', j')))) →
                  S.frameParameterValue ξ₁ = ξ (vZ (Sum.inr (Sum.inl ()))) →
                  (∀ l, S.aValues ξ₁ l = ξ (vZ (Sum.inr (Sum.inr l)))) →
                  S.tValue ξ₁ = ξ (toB2 TA.embeddingData.parameter) →
                  S.xValues ξ₁ = Matrix.vecMul
                    (fun l => ξ (toB2 (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))))
                    (S.groupMatrix ξ₁) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.pointValues ξ₁ v) ∧
                    setNorm ξ (↑JB : Set (Localization.Away (S.frameDeterminant B₁))) =
                      setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

def TubeChartIdealCondition (S : JetSetup k A K Q q m) (T6 : S.TubeCover) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) : Prop :=
  ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj h₁ h₂
        ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
          let A₁ := TA.embeddingData.fittingChartAt g Jm
          letI : Algebra k A₁ := ((algebraMap (Q.Chart h₁ h₂) A₁).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
          ∃ JS : Ideal A₁, (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter) ^ (k₀ * d) ∈ JS ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (η : A₁ →ₐ[k] HahnRing κ), 0 < hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) →
                hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) < 1 →
                ∀ P : Q.FibrePoint (HahnRing κ),
                  (∀ s : Q.bigradedAlgebra, P.eval s = η (algebraMap (Q.Chart h₁ h₂) A₁ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s))) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                      y ⟨_, hv⟩ = S.basePointCoordinates P (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) v) ∧
                    setNorm η (↑JS : Set A₁) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

def TubeChartIdealOfLift : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (ι : Type)
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    TubeChartLiftCondition S T6 Ach J k₀ d → TubeChartIdealCondition S T6 Ach J k₀ d

end

end Desingularization.FunctorialResolution.FormalTubes
