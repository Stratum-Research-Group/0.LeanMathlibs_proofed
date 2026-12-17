import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoverExistence
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

namespace ChartCover

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

private lemma isUnit_scale_det {R B : Type u} [CommRing R] [CommRing B] (ψ : MvPolynomial S.FrameVariables R →+* B)
    (h : IsUnit (ψ (S.frameDeterminant R))) :
    IsUnit (ψ (MvPolynomial.X (Sum.inr (Sum.inl ()))) *
      (Matrix.of fun a b : Fin S.jetData.rank => ψ (MvPolynomial.X (Sum.inl (a, b)))).det) := by
  have hM : ψ.mapMatrix (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables R)) =
      Matrix.of fun a b : Fin S.jetData.rank => ψ (MvPolynomial.X (Sum.inl (a, b))) := Matrix.ext fun a b => rfl
  unfold JetSetup.frameDeterminant at h
  rw [map_mul, RingHom.map_det, hM, mul_comm] at h
  exact h

private lemma frameDeterminant_isUnit :
    IsUnit (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))
      (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))) := by
  let R := MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)
  let D : R := S.frameDeterminant (S.TubeChartAlgebra TA g Jm)
  exact IsLocalization.Away.algebraMap_isUnit (R := R) (S := Localization.Away D) D

private lemma tubeIdeal_map_mem_span {B : Type u} [CommRing B] (c : S.TubeChartAlgebra TA g Jm →+* B) {x : S.TubeRing i j} (hx : x ∈ TA.embeddingData.vanishingIdeal S.innerBound) :
    c (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) x) ∈
      Ideal.span {c (algebraMap (S.TubeRing i j) (S.TubeChartAlgebra TA g Jm) TA.embeddingData.parameter) ^ S.innerBound} := by
  obtain ⟨y, hy⟩ := S.tube_ideal_mem_chart_pow TA g Jm hx
  rw [hy, map_mul, map_pow]
  exact Ideal.mem_span_singleton'.2 ⟨c y, mul_comm _ _⟩

def chartDataOfBlowup : ChartData S TA (S.FrameChartAlgebra TA g Jm) where
  hom := S.toFrameChartAlgebra TA g Jm
  hom_tubeIdeal_mem := fun _ hx => tubeIdeal_map_mem_span S TA g Jm ((algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp
    MvPolynomial.C) hx
  hom_algebraMap := fun _ => rfl
  frame := Matrix.of fun a b => S.frameVariable TA g Jm (Sum.inl (a, b))
  scale := S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))
  isUnit_scale_mul_det := isUnit_scale_det S (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm))
    (frameDeterminant_isUnit S TA g Jm)
  shift := fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))

variable [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))

private lemma fractionCompatibility_of_blowup : FractionCompatibility (chartDataOfBlowup S TA g Jm) (S.frameChartToField TA g Jm) (S.frameChartRingLift TA g Jm hu) := by
  refine ⟨fun c => ?_, ?_, fun a b => ?_⟩
  · exact (IsLocalization.Away.lift_eq _ hu _).trans (MvPolynomial.eval₂Hom_C _ _ _)
  · exact (IsLocalization.Away.lift_eq _ hu _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  · exact (IsLocalization.Away.lift_eq _ hu _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private lemma psi_coordinate_eq (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate v) = S.coordinateImage TA g Jm hu v := by
  exact (IsFractionRing.lift_algebraMap (K := S.AmbientFunctionField) hinj _).trans (MvPolynomial.aeval_X _ _)

private lemma coordinateCompatibility_of_blowup : CoordinateCompatibility (chartDataOfBlowup S TA g Jm) (S.frameChartToField TA g Jm) (S.frameChartRingLift TA g Jm hu) (S.coordinateFieldMap TA g Jm hu hinj) := by
  refine ⟨fun l => ?_, ?_, fun j' => ?_⟩
  · exact psi_coordinate_eq S TA g Jm hu hinj (Sum.inl l)
  · exact psi_coordinate_eq S TA g Jm hu hinj (Sum.inr (Sum.inl ()))
  · exact psi_coordinate_eq S TA g Jm hu hinj (Sum.inr (Sum.inr j'))

omit [IsDomain (S.FrameChartAlgebra TA g Jm)] in
private theorem unitElement_ne_zero [IsDomain (S.FrameChartAlgebra TA g Jm)] : S.frameFactor TA g Jm ≠ 0 := by
  haveI := S.tubeChartRing_isDomain (i := i) (j := j)
  haveI : IsIntegrallyClosed (S.TubeRing i j) := IntegrallyClosedCharts.isIntegrallyClosed_of_etale_over_polynomial _ TA.embeddingData.etale_coordinates
  have hT := S.tubeChartRing_parameter_ne_zero TA
  have hδ : TA.embeddingData.jacobianDet g Jm ≠ 0 := fun hδ => one_ne_zero (S.normalizedChart_trivial_of_discriminant_zero TA g Jm hδ)
  have he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := mul_ne_zero hT hδ
  haveI : IsDomain (S.TubeChartAlgebra TA g Jm) := (S.blowupChart_isDomain_integrallyClosed TA g Jm he).1
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors (S.scale_det_ne_zero (S.TubeChartAlgebra TA g Jm))
  intro h0
  have hf0 : S.f ≠ 0 := S.quotient.1
  apply hf0
  apply MvPolynomial.C_injective (σ := Option (Fin S.jetData.rank)) (R := powerSubalgebra k Q.baseIdeal q)
  apply S.tubeChartRing_algebraMap_injective (i := i) (j := j)
  apply S.blowupChart_algebraMap_injective TA g Jm he
  apply MvPolynomial.C_injective (σ := S.FrameVariables)
  apply IsLocalization.injective (S.FrameChartAlgebra TA g Jm) hM
  simp only [map_zero]
  exact h0

def BlowupCoverProperty (D : S.PatchAtlas) : Prop :=
    ∃ (N : ℕ) (pa : Fin N → Fin D.numPatches) (w : Fin N → S.FrameChartAlgebra TA g Jm) (e₁ e₂ e₃ : Fin N → ℕ),
      S.frameFactor TA g Jm ≠ 0 ∧ Ideal.span (Set.range w) ⊔ Ideal.span {S.tubeParameter TA g Jm} = ⊤ ∧
      ∀ x, w x ≠ 0 ∧ IsPatch D (pa x) ∧
        S.frameChartToField TA g Jm (w x) = S.frameChartToField TA g Jm (S.frameFactor TA g Jm) ^ e₁ x *
          S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)) ^ e₂ x * S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)) ^ e₃ x ∧
        (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x)) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x)) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x))

private theorem exists_cover_of_blowup (D : S.PatchAtlas) (hL : S.SmoothChartsExist) (hC : D.IsCovering) :
    ∃ (N : ℕ) (pa : Fin N → Fin D.numPatches) (w : Fin N → S.FrameChartAlgebra TA g Jm) (e₁ e₂ e₃ : Fin N → ℕ),
      S.frameFactor TA g Jm ≠ 0 ∧ Ideal.span (Set.range w) ⊔ Ideal.span {S.tubeParameter TA g Jm} = ⊤ ∧
      ∀ x, w x ≠ 0 ∧ IsPatch D (pa x) ∧
        S.frameChartToField TA g Jm (w x) = S.frameChartToField TA g Jm (S.frameFactor TA g Jm) ^ e₁ x *
          S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)) ^ e₂ x * S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)) ^ e₃ x ∧
        (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x)) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x)) ∧
        (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator (pa x)))⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm (w x)) := by
  have h := exists_cover (d := chartDataOfBlowup S TA g Jm) (ι := S.frameChartToField TA g Jm)
    (IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (fractionCompatibility_of_blowup S TA g Jm hu) (coordinateCompatibility_of_blowup S TA g Jm hu hinj) D hL hC
  refine h.elim fun N h => h.elim fun pa h => h.elim fun w h => h.elim fun e₁ h => h.elim fun e₂ h =>
    h.elim fun e₃ h => ?_
  exact ⟨N, pa, w, e₁, e₂, e₃, unitElement_ne_zero S TA g Jm, h.1, h.2⟩

theorem cover_of_blowup (D : S.PatchAtlas) (hL : S.SmoothChartsExist) (hC : D.IsCovering) :
    BlowupCoverProperty S TA g Jm hu hinj D :=
  exists_cover_of_blowup S TA g Jm hu hinj D hL hC

end ChartCover

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
