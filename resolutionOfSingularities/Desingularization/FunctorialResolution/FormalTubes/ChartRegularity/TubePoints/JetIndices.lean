import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.CorrectedPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

attribute [local instance] JetSetup.chartAlgebra JetSetup.tubeRingAlgebra

theorem residue_eq_of_norm_sub_lt_one {x y : HahnRing κ} (h : hahnNorm (x - y) < 1) : residue x = residue y := by
  have h0 : residue (x - y) = 0 := residue_eq_zero_iff.2 h
  have hc : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := HahnSeries.coeff_sub
  unfold residue at h0 ⊢
  rw [hc] at h0
  exact sub_eq_zero.1 h0

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) {g : Fin TA.embeddingData.codim → S.TubeRing i j} {Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords}

abbrev tubePoint (η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ) : Q.FibrePoint (HahnRing κ) :=
  Desingularization.FunctorialResolution.JetTubes.JetSetup.pointOfChart h₁ h₂ (η₁.comp (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)))

abbrev jetIndex (l : Fin S.jetData.rank) : Fin TA.embeddingData.numCoords := TA.embeddingData_rank ▸ Fin.castAdd S.dim l

abbrev parameterIndex (l : Fin S.dim) : Fin TA.embeddingData.numCoords := TA.embeddingData_rank ▸ Fin.natAdd S.jetData.rank l

theorem coordinate_jetIndex (l : Fin S.jetData.rank) : TA.embeddingData.coord (jetIndex S TA l) =
    algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)) := by
  have h := TA.embeddingData_coordinates (Fin.castAdd S.dim l)
  rw [Fin.append_left] at h
  exact h

theorem coordinate_parameterIndex (l : Fin S.dim) : TA.embeddingData.coord (parameterIndex S TA l) =
    algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C (S.etaleCoordinates l)) := by
  have h := TA.embeddingData_coordinates (Fin.natAdd S.jetData.rank l)
  rw [Fin.append_right] at h
  exact h

theorem structureMap_X (l : Fin S.jetData.rank) : TA.embeddingData.restriction (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (S.isJetOf.1 l)) := by
  rw [TA.embeddingData_map]
  unfold Rees.chartPolynomialEval
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

theorem structureMap_C (c : powerSubalgebra k Q.baseIdeal q) : TA.embeddingData.restriction (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
    algebraMap A (Q.Chart h₁ h₂) (S.jetLift c) := by
  rw [TA.embeddingData_map]
  unfold Rees.chartPolynomialEval
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rfl

theorem tubePoint_jet (η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ) (l : Fin S.jetData.rank) : S.formalPointCoordinates (tubePoint S TA η₁) (Sum.inl l) =
    η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (TA.embeddingData.restriction (TA.embeddingData.coord (jetIndex S TA l)))) := by
  rw [coordinate_jetIndex, structureMap_X]
  rfl

theorem sectionCoordinate_tubePoint (η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ) (c : powerSubalgebra k Q.baseIdeal q) : S.formalPointSectionValues (tubePoint S TA η₁) c =
    η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
      (TA.embeddingData.restriction (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) := by
  rw [structureMap_C, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
  rfl

theorem tubePoint_parameter (η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ) (l : Fin S.dim) : S.formalPointCoordinates (tubePoint S TA η₁) (Sum.inr l) =
    η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (TA.embeddingData.restriction (TA.embeddingData.coord (parameterIndex S TA l)))) := by
  rw [coordinate_parameterIndex]
  exact sectionCoordinate_tubePoint S TA η₁ (S.etaleCoordinates l)

end

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
