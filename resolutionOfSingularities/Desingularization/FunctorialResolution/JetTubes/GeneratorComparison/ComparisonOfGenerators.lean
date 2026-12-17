import Desingularization.FunctorialResolution.JetTubes.JetSetup.GeneratorCharts.ChartArcs
import Desingularization.FunctorialResolution.JetTubes.SubalgebraArcNorms.SpanNormIdentities
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.BlowupChartPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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

namespace GeneratorComparison

theorem inv_mem_away_away {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (f b : K) :
    f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) b :=
  Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))

theorem max_mul_rearrange {a b c J τ t : ℝ} (hnf : a = max c (J * τ)) (hj : b = J) (ht : t = τ) :
    max a (τ * b) = max c (t * J) := by
  rw [hnf, hj, ht, mul_comm J τ, max_assoc, max_self]

end GeneratorComparison

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

private def JetSetup.GeneratorCharts.chartPointOfTube {D : S.PatchAtlas} {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)}
    {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)} (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) [IsDomain (S.FrameChartAlgebra TA g Jm)]
    (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) {a : Fin D.numPatches}
    {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (R : Subalgebra k (S.FrameChartField TA g Jm))
    (hE : ∀ e, S.tubeToFraction TA g Jm e ∈ R) (hZ : ∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ R)
    (hdet : (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
        (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ R)
    (hf : (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameFactor TA g Jm))⁻¹ ∈ R)
    (hD0 : ∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ R)
    (κ : Type u) [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (y : HahnArc k κ R ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩) :
    sSup ((fun e => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e)) '' (TA.embeddingData.vanishingIdeal S.innerBound : Set (S.TubeRing i j))) ≤
        hahnNorm (y.toAlgHom ⟨_, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩) ^ S.innerBound ∧
      sSup ((fun z => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.coordinateFieldMap TA g Jm hu hinj (blowupRingToField hh 𝔞 b hb z))) ''
          (jj : Set (S.normalizedChart h 𝔞 b))) =
        sSup ((fun e => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e)) '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j))) ∧
      sSup ((fun z => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.coordinateFieldMap TA g Jm hu hinj (blowupRingToField hh 𝔞 b hb z))) ''
          (nf : Set (S.normalizedChart h 𝔞 b))) =
        max (sSup ((fun e => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e)) '' (TA.embeddingData.newtonIdeal S.tubeLevel : Set (S.TubeRing i j))))
          (sSup ((fun e => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e)) '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j))) *
            hahnNorm (y.toAlgHom ⟨_, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩) ^ S.M) := by
  have hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R := hD0 _ (ChartSubalgebras.parameter_mem_base D a)
  have hE3 : ∀ e, S.tubeToFractionAlgHom TA g Jm e ∈ R := hE
  have hf3 : (S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)))⁻¹ ∈ R := hf
  have hlg := JetSetup.GeneratorCharts.isUnit_scale_det_in_subalgebra S TA g Jm R hZ hdet
  have hinvY : (S.baseEmbedding h)⁻¹ ∈ D.blowupChart a :=
    (show D.patchRing a ≤ D.blowupChart a from Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart _ _ _) ((congrArg (fun t => t⁻¹ ∈ D.patchRing a) hP.2.2.2.2.2.2.1).mp
      (JetTubes.GeneratorComparison.inv_mem_away_away S.normalizedBaseAlgebra (D.firstDenominator a) (D.secondDenominator a)))
  have hinvR : (S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding h))⁻¹ ∈ R :=
    (congrArg (· ∈ R) (map_inv₀ (S.coordinateFieldMap TA g Jm hu hinj) (S.baseEmbedding h))).mp (hD0 _ hinvY)
  have hχ := JetSetup.GeneratorCharts.isUnit_shifted_coordinate S TA g Jm R hE3 hZ hlg hf3 hu hinj hh hinvR
  have hξu : IsUnit ((y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE3 hZ hlg hf3 hu)) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) :=
    hχ.map y.toAlgHom
  have h0 := JetTubes.SubalgebraArcNorms.restrictArc_parameter_ne_zero (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 (PatchAtlas.mem_patchRing_T a) hT y
  have h1 := JetTubes.SubalgebraArcNorms.norm_restrictArc_parameter_lt_one (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 (PatchAtlas.mem_patchRing_T a) hT y
  have hmemK : ∀ z, toField hh z ∈ D.blowupChart a := fun z =>
    (show D.patchRing a ≤ D.blowupChart a from Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart _ _ _) ((congrArg (toField hh z ∈ ·) hP.2.2.2.2.2.2.2.2.1).mpr (toField_mem_localizedChart hh b z))
  have hsubt : ∀ z : S.DilatationPolynomialRing h, IsLocalization.Away.lift _ hχ (φ z) =
      (⟨S.coordinateFieldMap TA g Jm hu hinj (toField hh z), hD0 _ (hmemK z)⟩ : R) := fun z =>
    Subtype.ext (genericPoint_compat_chart (hσ := S.constantsToSubalgebra_algebraMap TA g Jm R hE3) (S.subalgebraGenericCoordinates TA g Jm R hE3 hZ hlg hf3 hu hinj) hh hP.2.1 hχ z).symm
  have hξ : ∀ z : S.DilatationPolynomialRing h, (IsLocalization.Away.lift _ hξu).comp φ z =
      JetTubes.SubalgebraArcNorms.restrictArc (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom ⟨toField hh z, hmemK z⟩ := fun z =>
    ((JetTubes.SubalgebraArcNorms.comp_away_lift (S.coordinateMapToSubalgebra TA g Jm R hE3 hZ hlg hf3 hu) hχ y.toAlgHom hξu (φ z)).symm.trans
      (congrArg y.toAlgHom (hsubt z))).trans
      (JetTubes.SubalgebraArcNorms.restrictArc_apply (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom (hmemK z)).symm
  have hc := (PatchAtlas.blowupChartPoint_lies_over (D := D)) hP
    (JetTubes.SubalgebraArcNorms.restrictArc (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom) h0 h1
    (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE3 hZ hlg hf3 hu)) hξu hξ
  have V := ChartComparison.values_on_descent_chart S hκ hP.2.1 (hP.2.2.2.1 φ hP.2.1) hP.2.2.2.2.1 hP.2.2.2.2.2.1
    (PatchAtlas.blowupChartPoint hP (JetTubes.SubalgebraArcNorms.restrictArc (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom) h0 h1)
    (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE3 hZ hlg hf3 hu)) hξu hc hi hj TA
    (JetSetup.GeneratorCharts.chartArc_isUnit_frame S TA g Jm R hE3 hZ hlg hf3 hu hinj hT y)
    (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE3 hu hinj hT y)
    (JetSetup.GeneratorCharts.chartArc_frameCoord S TA g Jm R hE3 hZ hlg hf3 hu hinj hT y)
    (JetSetup.GeneratorCharts.chartArc_constant S TA g Jm R hE3 hZ hlg hf3 hu hinj hT y)
    (JetSetup.GeneratorCharts.chartArc_parameter S TA g Jm R hE3 hZ hlg hf3 hu hinj hT y)
  have eE : ∀ I : Set (S.TubeRing i j), supNorm (JetSetup.GeneratorCharts.chartArc S TA g Jm R hE3 hu hinj hT y) I =
      sSup ((fun e => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.tubeToFraction TA g Jm e)) '' I) := fun I =>
    JetTubes.SubalgebraArcNorms.norm_eq_sSup_of_pointwise _ I _ (fun e => JetSetup.GeneratorCharts.norm_tubeToSubalgebra S TA g Jm R hE3 hE y e)
  have eD : ∀ I : Set (S.normalizedChart h 𝔞 b),
      supNorm (PatchAtlas.blowupChartPoint hP (JetTubes.SubalgebraArcNorms.restrictArc (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom) h0 h1) I =
        sSup ((fun z => JetTubes.SubalgebraArcNorms.subNorm R y.toAlgHom.toRingHom (S.coordinateFieldMap TA g Jm hu hinj (blowupRingToField hh 𝔞 b hb z))) '' I) := fun I =>
    JetTubes.SubalgebraArcNorms.norm_eq_sSup_of_pointwise _ I _ (fun z =>
      JetTubes.SubalgebraArcNorms.norm_restrictArc (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y.toAlgHom ((PatchAtlas.standardChartMap_mem_blowupChart (D := D)) hP z))
  have eT : S.tValue (y.toAlgHom.comp (S.coordinateMapToSubalgebra TA g Jm R hE3 hZ hlg hf3 hu)) = y.toAlgHom ⟨_, hT⟩ :=
    (JetSetup.GeneratorCharts.chartArc_parameter S TA g Jm R hE3 hZ hlg hf3 hu hinj hT y).symm.trans
      ((congrArg (fun e => y.toAlgHom (S.tubeToSubalgebra TA g Jm R hE3 e)) TA.embeddingData_parameter).symm.trans
        (congrArg y.toAlgHom (JetSetup.GeneratorCharts.tubeToSubalgebra_parameter S TA g Jm R hE3 hu hinj hT)))
  exact ⟨(eE _).symm.trans_le (V.2.1.trans_eq (congrArg (fun t => hahnNorm t ^ S.innerBound) eT)),
    (eD _).symm.trans (V.2.2.1.trans (eE _)),
    (eD _).symm.trans (V.2.2.2.trans (congrArg₂ max (eE _)
      (congrArg₂ (· * ·) (eE _) (congrArg (fun t => hahnNorm t ^ S.M) eT))))⟩

theorem generator_comparison (D : S.PatchAtlas) : S.GeneratorComparison D := by
  intro _h62 hG _hF _hC i j a' b' h₁ h₂ hi hj TA g Jm _hg _ hu hinj a hPa R hE hZ hdet hf hD0
  refine Exists.elim hPa fun h hPa => Exists.elim hPa fun hh hPa => Exists.elim hPa fun φ hPa =>
    Exists.elim hPa fun 𝔞 hPa => Exists.elim hPa fun 𝔟 hPa => Exists.elim hPa fun b hPa =>
    Exists.elim hPa fun hb hPa => Exists.elim hPa fun n hPa => Exists.elim hPa fun jj hPa =>
    Exists.elim hPa fun nf hP => ?_
  have hT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ∈ R := hD0 _ (ChartSubalgebras.parameter_mem_base D a)
  refine ⟨?_, ?_, ?_⟩
  · intro κ _ _ hκ y
    have C := JetSetup.GeneratorCharts.chartPointOfTube S hi hj TA g Jm hu hinj hP R hE hZ hdet hf hD0 κ hκ y
    exact (JetTubes.SubalgebraArcNorms.norm_span_insert y (S.tubeToFraction TA g Jm) hE _ (pow_mem hT S.innerBound)).trans
      ((max_eq_left (C.1.trans_eq (JetTubes.SubalgebraArcNorms.norm_pow_subalgebra y.toAlgHom hT S.innerBound).symm)).trans
        (JetTubes.SubalgebraArcNorms.norm_span_singleton y (pow_mem hT S.innerBound)).symm)
  · intro κ _ _ hκ y
    have C := JetSetup.GeneratorCharts.chartPointOfTube S hi hj TA g Jm hu hinj hP R hE hZ hdet hf hD0 κ hκ y
    exact (JetTubes.SubalgebraArcNorms.jacobian_norm_chain (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 y (D.fittingGenerator a) (hG.fittingGenerator_mem a)
      (blowupRingToField hh 𝔞 b hb) ((PatchAtlas.standardChartMap_mem_blowupChart (D := D)) hP) (jj : Set (S.normalizedChart h 𝔞 b))
      hP.2.2.2.2.2.2.2.2.2.2.2.1).trans
      (C.2.1.trans (JetTubes.SubalgebraArcNorms.norm_span_image_eq_sSup y (S.tubeToFraction TA g Jm) hE _).symm)
  · intro κ _ _ hκ y
    have C := JetSetup.GeneratorCharts.chartPointOfTube S hi hj TA g Jm hu hinj hP R hE hZ hdet hf hD0 κ hκ y
    exact (JetTubes.SubalgebraArcNorms.normal_norm_chain (D.blowupChart a) R (S.coordinateFieldMap TA g Jm hu hinj) hD0 (D.weightedFittingGenerator a) (D.fittingGenerator a) (hG.weightedFittingGenerator_mem a)
      (hG.fittingGenerator_mem a) (ChartSubalgebras.parameter_mem_base D a) S.M (blowupRingToField hh 𝔞 b hb) ((PatchAtlas.standardChartMap_mem_blowupChart (D := D)) hP)
      (nf : Set (S.normalizedChart h 𝔞 b)) (jj : Set (S.normalizedChart h 𝔞 b)) hP.2.2.2.2.2.2.2.2.2.2.2.2 hP.2.2.2.2.2.2.2.2.2.2.2.1 y).trans
      ((JetTubes.GeneratorComparison.max_mul_rearrange C.2.2 C.2.1 (JetTubes.SubalgebraArcNorms.norm_pow_subalgebra y.toAlgHom hT S.M)).trans
        (JetTubes.SubalgebraArcNorms.norm_span_union_mul y (S.tubeToFraction TA g Jm) hE _ _ (pow_mem hT S.M)).symm)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
