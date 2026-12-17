import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.PointLifts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] JetSetup.chartAlgebra JetSetup.tubeRingAlgebra

private theorem exists_restriction_map {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) :
    ∃ β : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.fittingChartAt g Jm, ∀ x : S.TubeRing i j,
      β (algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) x) =
        algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (TA.embeddingData.restriction.toRingHom x) := by
  obtain ⟨β, hβ⟩ := exists_restriction_ringHom TA.embeddingData S.tubeLevel S.innerBound S.M
    (TA.embeddingData.jacobianDet g Jm)
    (by rw [TA.fiberData_height]; have h := S.consts.2.2; omega)
    (by rw [TA.fiberData_height]; have h := S.consts.2.2; omega)
  exact ⟨β, fun x => hβ x⟩

private theorem tube_map_C {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (c : powerSubalgebra k Q.baseIdeal q) :
    TA.embeddingData.restriction.toRingHom (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
      algebraMap A (Q.Chart h₁ h₂) (S.jetLift c) := by
  show TA.embeddingData.restriction _ = _
  rw [TA.embeddingData_map]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem tube_map_X {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (l : Fin S.jetData.rank) :
    TA.embeddingData.restriction.toRingHom (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (S.isJetOf.1 l)) := by
  show TA.embeddingData.restriction _ = _
  rw [TA.embeddingData_map]
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem algebraMap_chart_tower {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (a : A) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra a) = algebraMap A (Q.Chart h₁ h₂) a := by
  exact (IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) a).symm

theorem tube_chart_ideal_of_lift : TubeChartIdealOfLift.{u} := by
  unfold TubeChartIdealOfLift
  intro k _ A K _ _ _ _ Q q m _ S T6 ι Ach J k₀ d hL
  unfold TubeChartIdealCondition
  intro i j a' b' hi hj h₁ h₂
  dsimp only
  intro g Jm hg
  have h12 := hL i j a' b' hi hj h₁ h₂ g Jm hg
  have hex := exists_restriction_map S (T6.chart i j a' b' hi hj h₁ h₂) g Jm
  refine hex.elim fun β hβ => ?_
  have hφT : (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction.toRingHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter = (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter := by
    show (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction _ = _
    rw [(T6.chart i j a' b' hi hj h₁ h₂).embeddingData_parameter, (T6.chart i j a' b' hi hj h₁ h₂).embeddingData_map, (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hk0 : ∀ c : k, algebraMap k (S.TubeRing i j) c =
      algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)
        (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal q) c)) := fun _ => rfl
  letI : Algebra k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) := ((algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
  have hAk : ∀ c : k, algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm)
      (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = algebraMap k ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm) c := fun _ => rfl
  exact exists_point_lift_abstract S (E0 := S.TubeRing i j)
    (B₁ := (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) (C0 := Q.Chart h₁ h₂) (A₁ := ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm))
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction.toRingHom
    (algebraMap (Q.Chart h₁ h₂) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.fittingChartAt g Jm))
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (algebraMap A (Q.Chart h₁ h₂))
    (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter (T6.chart i j a' b' hi hj h₁ h₂).fiberData.parameter β hβ hφT (tube_map_C S (T6.chart i j a' b' hi hj h₁ h₂)) (tube_map_X S (T6.chart i j a' b' hi hj h₁ h₂))
    (algebraMap_chart_tower h₁ h₂) hk0 hAk Ach J k₀ d h12

end

end Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints
