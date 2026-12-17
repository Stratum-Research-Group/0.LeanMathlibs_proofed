import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraTubeChartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraFrameChartAlgebra

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) : Prop :=
  ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (g : Fin (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim → S.TubeRing i j) (Jm : Fin (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.codim ↪
      Fin (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.numCoords), (∀ ι', g ι' ∈ (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ JB : Ideal (S.FrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm),
      S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm ^ (k₀ * d) ∈ JB →
      _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter JB (S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (ξ : S.FrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
          0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ (S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm)) →
          _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ (S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm)) < 1 →
          ∀ ξ₁ : S.ParameterRing →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
            (∀ c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c = ξ (S.toFrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm
              (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
            (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (S.frameVariable (T6.chart i j a' b' hi hj h₁ h₂) g Jm (Sum.inl (i', j')))) →
            S.frameParameterValue ξ₁ = ξ (S.frameVariable (T6.chart i j a' b' hi hj h₁ h₂) g Jm (Sum.inr (Sum.inl ()))) →
            (∀ l, S.aValues ξ₁ l = ξ (S.frameVariable (T6.chart i j a' b' hi hj h₁ h₂) g Jm (Sum.inr (Sum.inr l)))) →
            S.tValue ξ₁ = ξ (S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm) →
            S.xValues ξ₁ = Matrix.vecMul (fun l => ξ (S.tubeCoordinate (T6.chart i j a' b' hi hj h₁ h₂) g Jm l)) (S.groupMatrix ξ₁) →
            ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
              (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.pointValues ξ₁ v) ∧
              _root_.Desingularization.FunctorialResolution.setNorm ξ (↑JB : Set (S.FrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm)) =
                _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB (S.tubeParameter (T6.chart i j a' b' hi hj h₁ h₂) g Jm)

end

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsOfTubeChartBlowups : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ) [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d → _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings S T6 Ach J k₀ d →
    ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
      (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
      let TA := T6.chart i j a' b' hi hj h₁ h₂
      ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
        let A₁ := TA.embeddingData.fittingChartAt g Jm
        letI : Algebra k A₁ := ((algebraMap (Q.Chart h₁ h₂) A₁).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
        ∀ JS : Ideal A₁, (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter) ^ (k₀ * d) ∈ JS →
          (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
            ∀ (η : A₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) →
              _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) < 1 →
              ∀ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
                (∀ s : Q.bigradedAlgebra, P.eval s = η (algebraMap (Q.Chart h₁ h₂) A₁ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s))) →
                ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
                  (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                    y ⟨_, hv⟩ = S.basePointCoordinates P (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) v) ∧
                  _root_.Desingularization.FunctorialResolution.setNorm η (↑JS : Set A₁) = _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) →
          _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
