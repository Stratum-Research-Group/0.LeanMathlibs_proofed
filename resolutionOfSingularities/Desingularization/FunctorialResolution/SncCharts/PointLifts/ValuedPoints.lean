import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.DeterminantLifts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoverData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoversOfBlowups
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.JetTubes.ValuationCenters.HahnMaximalIdeal
namespace Desingularization.FunctorialResolution.SncCharts.PointLifts.ValuedPoints
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m)

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraTubeChartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
  {κ : Type u} [Field κ] [Algebra k κ]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PointLifts.isUnit_apply_of_lt_one (ξ : S.FrameChartAlgebra TA g Jm →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (h1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ (S.tubeParameter TA g Jm)) < 1) : IsUnit (ξ (S.frameFactor TA g Jm)) := by
  refine _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.isUnit_of_not_mem_hahnMaximalIdeal fun hf => ?_
  have hT : ξ (S.tubeParameter TA g Jm) ∈ _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.hahnMaximalIdeal κ := _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.mem_hahnMaximalIdeal.2 h1
  exact _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.unitElement_not_mem_of_parameter_mem (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.chartDataOfBlowup S TA g Jm) ((_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.hahnMaximalIdeal κ).comap ξ) hT hf

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.PointLifts.exists_pointLift_of_lt_one (ξ : S.FrameChartAlgebra TA g Jm →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (h1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ (S.tubeParameter TA g Jm)) < 1) :
    ∃ ξ₁ : S.ParameterRing →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
      (∀ c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c = ξ (S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) ∧
      (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (S.frameVariable TA g Jm (Sum.inl (i', j')))) ∧
      S.frameParameterValue ξ₁ = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) ∧
      (∀ l, S.aValues ξ₁ l = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))) ∧
      S.tValue ξ₁ = ξ (S.tubeParameter TA g Jm) ∧
      S.xValues ξ₁ = Matrix.vecMul (fun l => ξ (S.tubeCoordinate TA g Jm l)) (S.groupMatrix ξ₁) := by
  let σ0 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := ξ.toRingHom.comp ((S.toFrameChartAlgebra TA g Jm).comp
    ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C))
  have hk : ∀ c : k, σ0 (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c := by
    intro c
    have e1 : (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) (MvPolynomial.C (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) c)) =
        @algebraMap k (S.TubeRing i j) _ _ (S.tubeRingAlgebra i j) c := by
      rw [← MvPolynomial.algebraMap_apply]; rfl
    show ξ (S.toFrameChartAlgebra TA g Jm ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) (MvPolynomial.C (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) c)))) = _
    rw [e1]
    exact ξ.commutes c
  have hdet : IsUnit ((Matrix.of fun a b => ξ (S.frameVariable TA g Jm (Sum.inl (a, b)))).det *
      ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ())))) :=
    _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.isUnit_det_mul_of_isUnit_determinantPolynomial S _ _ (ξ.toRingHom.comp (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.awayDeterminantMap S TA g Jm))
      ((_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.isUnit_awayDeterminantMap_determinantPolynomial S TA g Jm).map ξ.toRingHom)
  have hf := _root_.Desingularization.FunctorialResolution.SncCharts.PointLifts.isUnit_apply_of_lt_one S TA g Jm ξ.toRingHom h1
  have hu : IsUnit (ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) *
      (Matrix.of fun a b => ξ (S.frameVariable TA g Jm (Sum.inl (a, b)))).det * σ0 S.f) := by
    rw [mul_comm (ξ _)]
    exact hdet.mul hf
  obtain ⟨ξ₁, h⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.liftPoint_spec S σ0 hk
    (Matrix.of fun a b => ξ (S.frameVariable TA g Jm (Sum.inl (a, b))))
    (ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ())))) hu (ξ (S.tubeParameter TA g Jm))
    (fun l' : Fin S.L => ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inr l'))))
    (Matrix.vecMul (fun l => ξ (S.tubeCoordinate TA g Jm l)) (Matrix.of fun a b => ξ (S.frameVariable TA g Jm (Sum.inl (a, b)))))
  refine ⟨ξ₁, fun c => h.1 c, fun i' j' => congrFun (congrFun h.2.1 i') j', h.2.2.1,
    fun l => h.2.2.2.1 l, h.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2, h.2.1]

end

end

end Desingularization.FunctorialResolution.SncCharts.PointLifts.ValuedPoints
