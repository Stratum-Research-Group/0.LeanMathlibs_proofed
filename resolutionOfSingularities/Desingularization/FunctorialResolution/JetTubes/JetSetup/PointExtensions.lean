import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartMatrices
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

section

variable {κ : Type u} [Field κ] [Algebra k κ] (ξ : S.FrameChartAlgebra TA g Jm →ₐ[k] HahnRing κ) (ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ)

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.point_base_eq_frame_ring (c : powerSubalgebra k Q.baseIdeal q) : S.baseMap ξ₁ c = ξ₁ (S.ofFraction (algebraMap
    (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.C c))) := by
  simp only [baseMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rfl

variable (hσ : ∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
    ξ (S.toFrameChartAlgebra TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c))))
  (hg : ∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (S.frameVariable TA g Jm (Sum.inl (i', j'))))
  (hl : S.frameParameterValue ξ₁ = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))))
  (ha : ∀ l, S.aValues ξ₁ l = ξ (S.frameVariable TA g Jm (Sum.inr (Sum.inr l))))
  (hT : S.tValue ξ₁ = ξ (S.tubeParameter TA g Jm))
  (hx : S.xValues ξ₁ = Matrix.vecMul (fun l => ξ (S.tubeCoordinate TA g Jm l)) (S.groupMatrix ξ₁))

include hσ in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.point_frameFactor_isUnit : IsUnit (ξ (S.frameFactor TA g Jm)) := by
  have e : ξ (S.frameFactor TA g Jm) = S.baseMap ξ₁ S.f := (hσ S.f).symm
  rw [e]
  simp only [baseMap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  apply IsUnit.map
  apply IsUnit.map
  have h := IsLocalization.Away.algebraMap_isUnit (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none * (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det * MvPolynomial.C S.f)
  rw [map_mul] at h
  rw [IsScalarTower.algebraMap_apply _ (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) _]
  exact isUnit_of_mul_isUnit_right h

include hσ hg hl ha hT hx in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.away_lift_coordinateValuesAway (hfu : IsUnit ((ξ : S.FrameChartAlgebra TA g Jm →+* HahnRing κ) (S.frameFactor TA g Jm))) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    IsLocalization.Away.lift (S.frameFactor TA g Jm) hfu (S.coordinateValuesAway TA g Jm v) = S.pointValues ξ₁ v := by
  refine Eq.trans (FrameLocalization.coordinateValues_map_of_frame_ring (fB := S.frameFactor TA g Jm) S.M S.f S.coefficientMap
    (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) _ _
    (S.tubeParameter TA g Jm) (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm)
    (ξ : S.FrameChartAlgebra TA g Jm →+* HahnRing κ) (IsLocalization.Away.lift (S := Localization.Away (S.frameFactor TA g Jm)) (S.frameFactor TA g Jm) hfu)
    (fun b => IsLocalization.Away.lift_eq _ _ b)
    ((ξ₁ : S.ParameterRing →+* HahnRing κ).comp MvPolynomial.C)
    (fun c => (S.point_base_eq_frame_ring ξ₁ c).symm.trans (hσ c)) hl (fun a b => hg a b) v) ?_
  rcases v with l | u | b
  · simp only [Sum.elim_inl, pointValues, constantValues]
    refine congrArg₂ HAdd.hAdd ?_ (congrArg₂ HMul.hMul (congrArg (fun x => x ^ S.M) hT.symm) (ha l).symm)
    rfl
  · simp only [Sum.elim_inr, Sum.elim_inl, pointValues]
    exact hT.symm
  · simp only [Sum.elim_inr, pointValues, hx, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun a' _ => congrArg₂ HMul.hMul rfl (hg a' b).symm

include hσ hg hl ha hT hx in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.subalgebraToLocalization_point_coordinate [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (R : Subalgebra k S.AmbientFunctionField) {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0)
    (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) (hm : IsUnit (ξ s))
    (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) (hv : S.ambientCoordinate v ∈ R) :
    SmoothCovers.awayPointExtension ξ hm (S.subalgebraToLocalization TA g Jm hu hinj R hs hR ⟨S.ambientCoordinate v, hv⟩) = S.pointValues ξ₁ v := by
  have hf : S.frameFactor TA g Jm ≠ 0 := S.frameFactor_ne_zero_of_isUnit TA g Jm hu
  have hfu : IsUnit ((ξ : S.FrameChartAlgebra TA g Jm →+* HahnRing κ) (S.frameFactor TA g Jm)) :=
    S.point_frameFactor_isUnit TA g Jm ξ ξ₁ hσ
  have hy : (S.awayToFractionField TA g Jm hs : Localization.Away s →+* S.FrameChartField TA g Jm)
      (S.subalgebraToLocalization TA g Jm hu hinj R hs hR ⟨S.ambientCoordinate v, hv⟩) =
      S.frameFactorAwayToField TA g Jm hf (S.coordinateValuesAway TA g Jm v) :=
    (S.subalgebraToLocalization_spec TA g Jm hu hinj R hs hR ⟨S.ambientCoordinate v, hv⟩).trans
      ((S.coordinateFieldMap_coordinate_eq_poly TA g Jm hu hinj v).trans
        (S.coordinatePolyMap_X_eq_away TA g Jm hf hu v))
  have e := FrameLocalization.away_lift_eq_of_fraction_eq
    (S.awayToFractionField TA g Jm hs : Localization.Away s →+* S.FrameChartField TA g Jm)
    (S.frameFactorAwayToField TA g Jm hf)
    (fun b => S.awayToFractionField_algebraMap TA g Jm hs b)
    (fun b => S.frameFactorAwayToField_algebraMap TA g Jm hf b)
    (IsFractionRing.injective _ _) _ _ hy (ξ : S.FrameChartAlgebra TA g Jm →+* HahnRing κ) hm hfu
  exact e.trans (S.away_lift_coordinateValuesAway TA g Jm ξ ξ₁ hσ hg hl ha hT hx hfu v)

end

theorem point_extensions_match_coordinates : S.PointExtensionsMatchCoordinates := by
  intro i j a' b' h₁ h₂ TA g Jm _ hu hinj κ _ _ ξ ξ₁ hσ hg hl ha hT hx R s hs hR hm v hv
  exact S.subalgebraToLocalization_point_coordinate TA g Jm ξ ξ₁ hσ hg hl ha hT hx hu hinj R hs hR hm v hv

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
