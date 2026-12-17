import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericPointCharacterization
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoordinateFieldMaps
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

private theorem algebraMap_sum_eq_vecMul {B B' F : Type u} [CommRing B] [CommRing B'] [CommRing F] [Algebra B B'] [Algebra B F]
    (ι : B' →+* F) (hι : ∀ x, ι (algebraMap B B' x) = algebraMap B F x) {n : Type} [Fintype n]
    (x : n → B) (z : n → n → B) (c : n) :
    algebraMap B F (∑ l, x l * z l c) =
      ι (Matrix.vecMul (fun l => algebraMap B B' (x l)) (Matrix.of fun a b => algebraMap B B' (z a b)) c) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum, map_mul, hι]

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra
attribute [local irreducible] EtaleCoordinateChart.ambientChart powerSubalgebra BigradedData.bigradedAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

set_option synthInstance.maxHeartbeats 1600000 in
abbrev localizedChartPolynomialAlgebra : Algebra (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) := inferInstance

attribute [local instance] localizedChartPolynomialAlgebra

abbrev localizedChartSigma (s : S.FrameChartAlgebra TA g Jm) : powerSubalgebra k Q.baseIdeal q →+* Localization.Away s :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s)).comp ((S.toFrameChartAlgebra TA g Jm).comp
    ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C))

private lemma localizedChartSigma_algebraMap (s : S.FrameChartAlgebra TA g Jm) (c : k) :
    S.localizedChartSigma TA g Jm s (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (Localization.Away s) c := by
  rfl

abbrev localizedChartMap (s : S.FrameChartAlgebra TA g Jm) : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm) →+* Localization.Away s :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s)).comp (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm))

abbrev localizedChartMatrix (s : S.FrameChartAlgebra TA g Jm) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (Localization.Away s) :=
  Matrix.of fun a b => S.localizedChartMap TA g Jm s (MvPolynomial.X (Sum.inl (a, b)))

abbrev localizedChartScalar (s : S.FrameChartAlgebra TA g Jm) : Localization.Away s := S.localizedChartMap TA g Jm s (MvPolynomial.X (Sum.inr (Sum.inl ())))

abbrev localizedChartBaseMap (s : S.FrameChartAlgebra TA g Jm) : S.TubeRing i j →+* Localization.Away s :=
  (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s)).comp (S.toFrameChartAlgebra TA g Jm)

private lemma localizedChart_isUnit {s : S.FrameChartAlgebra TA g Jm} (hf : IsUnit (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s) (S.frameFactor TA g Jm))) :
    IsUnit (S.localizedChartScalar TA g Jm s * (S.localizedChartMatrix TA g Jm s).det * S.localizedChartSigma TA g Jm s S.f) := by
  have h1 : IsUnit (S.localizedChartMap TA g Jm s (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))) :=
    (IsLocalization.Away.algebraMap_isUnit _).map (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s))
  have hdet : (S.localizedChartMatrix TA g Jm s).det =
      S.localizedChartMap TA g Jm s (Matrix.of fun a b =>
        (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))).det :=
    ((S.localizedChartMap TA g Jm s).map_det _).symm
  have h2 : S.localizedChartScalar TA g Jm s * (S.localizedChartMatrix TA g Jm s).det =
      S.localizedChartMap TA g Jm s (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)) :=
    (congrArg (S.localizedChartScalar TA g Jm s * ·) hdet).trans
      ((mul_comm _ _).trans (map_mul (S.localizedChartMap TA g Jm s) _ _).symm)
  have h3 : S.localizedChartSigma TA g Jm s S.f =
      (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s)) (S.frameFactor TA g Jm) := rfl
  exact (congrArg IsUnit (congrArg₂ (· * ·) h2 h3)).mpr (h1.mul hf)

private lemma localizedChartBaseMap_mem_span_pow {s : S.FrameChartAlgebra TA g Jm} {x : S.TubeRing i j} (hx : x ∈ TA.embeddingData.vanishingIdeal S.innerBound) :
    S.localizedChartBaseMap TA g Jm s x ∈ Ideal.span {S.localizedChartBaseMap TA g Jm s TA.embeddingData.parameter ^ S.innerBound} := by
  have H := S.tube_ideal_mem_chart_pow TA g Jm hx
  let ψ : S.TubeChartAlgebra TA g Jm →+* Localization.Away s :=
    (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s)).comp
      ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp
        MvPolynomial.C)
  have h : S.localizedChartBaseMap TA g Jm s x =
      ψ (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) TA.embeddingData.parameter ^ S.innerBound *
        H.choose) :=
    congrArg ψ H.choose_spec
  refine Ideal.mem_span_singleton'.2 ⟨ψ H.choose, ?_⟩
  refine (mul_comm _ _).trans (h.trans ?_).symm
  exact (map_mul ψ _ _).trans (congrArg (· * ψ H.choose) (map_pow ψ _ _))

variable [IsDomain (S.FrameChartAlgebra TA g Jm)] {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) (hu : S.FrameDenominatorIsUnit TA g Jm)
  (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
  (hf : IsUnit (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away s) (S.frameFactor TA g Jm)))

private lemma localizedChart_frame (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    S.awayToFractionField TA g Jm hs (S.frameRingLift (S.localizedChartSigma TA g Jm s) (S.localizedChartMatrix TA g Jm s) (S.localizedChartScalar TA g Jm s) (S.localizedChart_isUnit TA g Jm hf) z) =
      S.frameChartRingLift TA g Jm hu z := by
  rw [S.generic_frame_lift_eq (S.awayToFractionField TA g Jm hs) _ _ _ _ (S.frameChartPolyEval TA g Jm) hu ?_ ?_ ?_ z]
  · rfl
  · intro c
    simp only [localizedChartSigma.eq_def, RingHom.comp_apply, S.awayToFractionField_algebraMap, frameChartPolyEval.eq_def,
      MvPolynomial.eval₂Hom_C]
  · simp only [localizedChartScalar.eq_def, localizedChartMap.eq_def, RingHom.comp_apply, S.awayToFractionField_algebraMap,
      frameChartPolyEval.eq_def, MvPolynomial.eval₂Hom_X']
  · intro a b
    simp only [localizedChartMatrix.eq_def, localizedChartMap.eq_def, Matrix.of_apply, RingHom.comp_apply,
      S.awayToFractionField_algebraMap, frameChartPolyEval.eq_def, MvPolynomial.eval₂Hom_X']

private lemma localizedChart_general_coordinates : S.MatchesGenericCoordinates (S.awayToFractionField TA g Jm hs) (S.coordinateFieldMap TA g Jm hu hinj) (S.localizedChartSigma TA g Jm s) (S.localizedChartMatrix TA g Jm s)
    (S.localizedChartScalar TA g Jm s) (S.localizedChart_isUnit TA g Jm hf) (algebraMap _ _ (S.tubeParameter TA g Jm))
    (fun l => algebraMap _ _ (S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))) (fun l => algebraMap _ _ (S.tubeCoordinate TA g Jm l)) := by
  refine ⟨fun l' => ?_, ?_, fun b => ?_⟩
  · refine (S.coordinateFieldMap_coordinate TA g Jm hu hinj _).trans ?_
    simp only [coordinateImage.eq_def, Sum.elim_inl, RingHom.toFun_eq_coe, map_add, map_mul, map_pow,
      S.awayToFractionField_algebraMap, S.localizedChart_frame TA g Jm hs hu hf]
    rfl
  · refine (S.coordinateFieldMap_coordinate TA g Jm hu hinj _).trans ?_
    simp only [coordinateImage.eq_def, Sum.elim_inr, Sum.elim_inl, RingHom.toFun_eq_coe,
      S.awayToFractionField_algebraMap]
  · refine (S.coordinateFieldMap_coordinate TA g Jm hu hinj (Sum.inr (Sum.inr b))).trans ?_
    simp only [coordinateImage.eq_def, Sum.elim_inr, RingHom.toFun_eq_coe]
    exact algebraMap_sum_eq_vecMul (S.awayToFractionField TA g Jm hs).toRingHom
      (fun x => S.awayToFractionField_algebraMap TA g Jm hs x) (fun l => S.tubeCoordinate TA g Jm l)
      (fun l c => S.frameVariable TA g Jm (Sum.inl (l, c))) b

end

theorem patchNormalization_of_localizedChart (D : S.PatchAtlas) : S.DescentCoordinatesInChart D := by
  intro _ _ _ i j a' b' h₁ h₂ TA g Jm _ hu hinj s hs hic hf hN a hdesc hinv₁ hinv₂ x hx
  obtain ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, -, hφ, -, hD, -, -, hfirst, hsecond, -, hchart, -⟩ := hdesc
  have hx' : x ∈ idealBlowupChart hh 𝔞 b := Eq.mp (congrArg (fun T => x ∈ T) hchart) hx
  have hinv₁' : (S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding h))⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range :=
    Eq.mp (congrArg (fun y => (S.coordinateFieldMap TA g Jm hu hinj y)⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range)
      hfirst) hinv₁
  have hinv₂' : (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range :=
    Eq.mp (congrArg (fun y => (S.coordinateFieldMap TA g Jm hu hinj y)⁻¹ ∈ (S.awayToFractionField TA g Jm hs).range)
      hsecond) hinv₂
  have hc := S.localizedChart_general_coordinates TA g Jm hs hu hinj hf
  have hR := NormalTargetMaps.normal_range_of_away_lift hs (S.awayToFractionField TA g Jm hs)
    (S.awayToFractionField_algebraMap TA g Jm hs) (S.awayToFractionField_injective TA g Jm hs)
  exact S.genericPoint_chartIdealCharacterization (t := algebraMap _ _ (S.tubeParameter TA g Jm))
    (X := fun l => algebraMap _ _ (S.tubeCoordinate TA g Jm l))
    (S.localizedChartSigma_algebraMap TA g Jm s) TA
    (S.localizedChartBaseMap TA g Jm s) (fun _ => rfl) rfl (fun _ => rfl)
    (fun _ hy => S.localizedChartBaseMap_mem_span_pow TA g Jm hy) (S.awayToFractionField_injective TA g Jm hs)
    hR hc hN hh hφ (hD φ hφ) hinv₁' hinv₂' x hx'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
