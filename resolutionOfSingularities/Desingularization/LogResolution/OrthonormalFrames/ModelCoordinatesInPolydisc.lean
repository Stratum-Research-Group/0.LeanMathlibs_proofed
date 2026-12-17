import Desingularization.LogResolution.OrthonormalFrames.ExpansionPointInPolydisc
import Desingularization.LogResolution.ContractionFlows.BaseMapJacobian
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n j : ℕ} {A B : Type u} [NormedField A] [NormedField B]

lemma map_baseToAll (hj : j ≤ n) (i : A →+* B) (f : MvPowerSeries (Fin j) A) :
    map i (baseToAll hj f) = baseToAll hj (map i f) := by
  unfold baseToAll
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

lemma hasConstantNorm_map {m : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero i).2 hf.1
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hf.2 I

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem inOpenUnitPolydisc_modelCoords_and_eq_evalTsum [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TaylorData L)
    (E' : BigIsometricExtension k E.Q) (Q : K →ₐ[k] E'.Q) (a : Fin n → E'.Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h))) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m))) ∧
    ∀ h : Y.S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)))
      (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)) := by
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have hci : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) ∧
      constantCoeff (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) = 0 := by
    intro m
    refine ⟨fun I => ?_, by rw [constantCoeff_map, constantCoeff_modelCoords, map_zero]⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ 1
    rw [E'.iso]
    exact coeffNormLeOne_modelCoords Y m I
  refine ⟨fun m => norm_evalTsum_lt_one_of_norm_coeff_le_one (hci m).1 (hci m).2 ha, fun h => ?_⟩
  rw [hQ, expansion_eq_subst_modelCoords hroot Y h, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_modelCoords Y))]
  exact Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.evalTsum_subst hci (hasBoundedCoeffs_seriesMapAlgHom_seriesMap Y E' h) ha

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
