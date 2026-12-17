import Desingularization.SemistableReduction.InitialFrames.PolydiscExpansion
import Desingularization.SemistableReduction.PthRootSeries.ModelBasis
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n j : ℕ} {A B : Type u} [NormedField A] [NormedField B]

lemma map_extendVars (hj : j ≤ n) (i : A →+* B) (f : MvPowerSeries (Fin j) A) :
    map i (extendVars hj f) = extendVars hj (map i f) := by
  unfold extendVars
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

lemma constNorm_map {m : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero i).2 hf.1
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hf.2 I

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem inD_modelCoords_and_eq_evalAt [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TaylorData L)
    (E' : BigIsometricExtension k E.Q) (Q : K →ₐ[k] E'.Q) (a : Fin n → E'.Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hQ : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h))) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoordSeries Y m))) ∧
    ∀ h : Y.S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoordSeries Y m)))
      (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)) := by
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have hci : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (E'.i : E.Q →+* E'.Q) (modelCoordSeries Y m)) ∧
      constantCoeff (map (E'.i : E.Q →+* E'.Q) (modelCoordSeries Y m)) = 0 := by
    intro m
    refine ⟨fun I => ?_, by rw [constantCoeff_map, constantCoeff_modelCoordSeries, map_zero]⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ 1
    rw [E'.iso]
    exact coeffsNormLeOne_modelCoordSeries Y m I
  refine ⟨fun m => norm_evalAt_lt_one_of_norm_coeff_le_one (hci m).1 (hci m).2 ha, fun h => ?_⟩
  rw [hQ, pointExpansion_eq_subst_modelCoordSeries hroot Y h, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_modelCoordSeries Y))]
  exact Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.evalAt_subst hci (isBdd_mapCoeffsAlgHom_embedding Y E' h) ha

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
