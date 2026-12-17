import Desingularization.FunctorialResolution.JetTubes.JetSetup.CanonicalFrames
import Desingularization.FunctorialResolution.JetTubes.JetSetup.InjectivityOfCanonicalPoints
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra
attribute [local instance high] framePolySelfAction frameChartSelfAction

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

variable [IsDomain (S.FrameChartAlgebra TA g Jm)]

lemma canonical_delta_ne_zero : TA.embeddingData.jacobianDet g Jm ≠ 0 := by
  intro h0
  have : Subsingleton (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))
      ⟨1, by simp [h0]⟩
  have : Subsingleton (S.TubeChartAlgebra TA g Jm) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have φ₀ : S.TubeChartAlgebra TA g Jm →+* S.FrameChartAlgebra TA g Jm :=
    (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm)).comp
      MvPolynomial.C
  have h1 := map_one φ₀
  rw [Subsingleton.elim (1 : S.TubeChartAlgebra TA g Jm) 0, map_zero] at h1
  exact zero_ne_one h1

private theorem coordinateFieldMap_algebraMap_X (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.coordinateFieldMap TA g Jm hu hinj (algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.X v)) =
      S.coordinateImage TA g Jm hu v := by
  simp only [coordinateFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
    coordinatePolyMap]
  exact MvPolynomial.aeval_X _ _

lemma canonical_general_coordinates (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) :
    S.MatchesGenericCoordinates (AlgHom.id k (S.FrameChartField TA g Jm)) (S.coordinateFieldMap TA g Jm hu hinj) (S.canonicalBaseMap TA g Jm) (S.canonicalFrameMatrix TA g Jm)
      (S.canonicalScalar TA g Jm) (S.canonical_denominator_isUnit TA g Jm hu) (S.canonicalParameter TA g Jm) (S.canonicalOffset TA g Jm) (S.canonicalCoordinate TA g Jm) := by
  unfold MatchesGenericCoordinates
  refine ⟨fun l' => ?_, ?_, fun b => ?_⟩
  · refine (coordinateFieldMap_algebraMap_X S TA g Jm hu hinj _).trans ((psiCoordinate_inl S TA g Jm hu l').trans ?_)
    simp only [AlgHom.id_apply]
  · refine (coordinateFieldMap_algebraMap_X S TA g Jm hu hinj _).trans ?_
    simp only [coordinateImage.eq_def, Sum.elim_inr, Sum.elim_inl, AlgHom.id_apply]
    rfl
  · refine (coordinateFieldMap_algebraMap_X S TA g Jm hu hinj _).trans
      ((coordinate_image_on_coordinates S TA g Jm hu b).trans ?_)
    simp only [AlgHom.id_apply]

private theorem canonicalPoint_parameterSubstitution (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (p : S.ParameterPolynomialRing) :
    S.canonicalPoint TA g Jm hu (S.parameterSubstitution p) =
      S.coordinateFieldMap TA g Jm hu hinj (S.polynomialEmbed p) := by
  have hX : ∀ v : Fin S.L ⊕ Unit, S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.X v)) =
      S.coordinateFieldMap TA g Jm hu hinj (S.polynomialEmbed (MvPolynomial.X v)) := by
    rintro (l | ⟨⟩)
    · have e : S.polynomialEmbed (MvPolynomial.X (Sum.inl l)) = algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.X (Sum.inl l)) := by
        simp [polynomialEmbed]
      have hs : S.parameterSubstitution (MvPolynomial.X (Sum.inl l)) =
          S.ofFraction (S.coefficientMap (MvPolynomial.X l)) +
            MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l)) := by
        simp [parameterSubstitution]
      refine (congrArg (S.canonicalPoint TA g Jm hu) hs).trans (Eq.trans ?_ ((psiCoordinate_inl S TA g Jm hu l).symm.trans
        ((coordinateFieldMap_algebraMap_X S TA g Jm hu hinj (Sum.inl l)).symm.trans
          (congrArg (S.coordinateFieldMap TA g Jm hu hinj) e.symm))))
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (canonical_point_on_frame_ring S TA g Jm hu _)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·)
          ((map_pow _ _ _).trans (congrArg (· ^ S.M) (canonical_point_on_parameter S TA g Jm hu)))
          (canonical_point_on_offsets S TA g Jm hu l))))
    · have e : S.polynomialEmbed (MvPolynomial.X (Sum.inr ())) = algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.X (Sum.inr (Sum.inl ()))) := by
        simp [polynomialEmbed]
      have hs : S.parameterSubstitution (MvPolynomial.X (Sum.inr ())) = MvPolynomial.X none := by
        simp [parameterSubstitution]
      have hci : S.coordinateImage TA g Jm hu (Sum.inr (Sum.inl ())) = S.canonicalParameter TA g Jm := by
        rfl
      exact (congrArg (S.canonicalPoint TA g Jm hu) hs).trans ((canonical_point_on_parameter S TA g Jm hu).trans
        (hci.symm.trans ((coordinateFieldMap_algebraMap_X S TA g Jm hu hinj _).symm.trans
          (congrArg (S.coordinateFieldMap TA g Jm hu hinj) e.symm))))
  have hext : (S.canonicalPoint TA g Jm hu).comp S.parameterSubstitution =
      (S.coordinateFieldMap TA g Jm hu hinj).comp S.polynomialEmbed :=
    MvPolynomial.algHom_ext fun v => (AlgHom.comp_apply _ _ _).trans ((hX v).trans (AlgHom.comp_apply _ _ _).symm)
  exact (AlgHom.comp_apply _ _ _).symm.trans ((AlgHom.congr_fun hext p).trans (AlgHom.comp_apply _ _ _))

private theorem canonicalPoint_substitution_rename_inl (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (h : MvPolynomial (Fin S.L) k) :
    S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) =
      S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding h) := by
  have e : S.polynomialEmbed (MvPolynomial.rename Sum.inl h) = S.baseEmbedding h := by
    simp [polynomialEmbed, baseEmbedding, MvPolynomial.rename_rename]
  exact (canonicalPoint_parameterSubstitution S TA g Jm hu hinj _).trans
    (congrArg (S.coordinateFieldMap TA g Jm hu hinj) e)

theorem canonicalPoint_rename_inl_isUnit (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) :
    IsUnit (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
  exact (congrArg IsUnit (canonicalPoint_substitution_rename_inl S TA g Jm hu hinj h)).mpr
    (isUnit_iff_ne_zero.2 ((map_ne_zero _).2 hh))

private theorem toField_C_algebraMap {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = S.polynomialEmbed p := by
  have hv : (S.chartDilatation h).val.toRingHom (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) =
      algebraMap (S.LocalizedParameterRing h) (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p) := rfl
  simp only [toField, MvPolynomial.eval₂Hom_C, subringToField, RingHom.comp_apply, hv, parameterAwayToField,
    IsLocalization.Away.lift_eq, awayToField]
  rfl

private theorem canonicalParameter_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) :
    S.canonicalParameter TA g Jm ≠ 0 := by
  have hP : Function.Injective (S.canonicalPoint TA g Jm hu) :=
    canonicalPoint_injective S TA g Jm hu (S.canonical_delta_ne_zero TA g Jm)
  have : Nontrivial (MatrixCoordinateLocalization (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank S.f) :=
    (S.frameChartRingLift TA g Jm hu).domain_nontrivial
  exact fun e => MvPolynomial.X_ne_zero (none : Option (Fin S.L ⊕ Fin S.jetData.rank))
    (hP ((canonical_point_on_parameter S TA g Jm hu).trans (e.trans (map_zero _).symm)))

private theorem canonicalPoint_substitution_parameter_pow_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) (n : ℕ) :
    S.canonicalPoint TA g Jm hu (S.parameterSubstitution (S.parameterVariable ^ n)) ≠ 0 := by
  have hs : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by
    simp [parameterSubstitution, parameterVariable]
  intro e
  have e' : S.canonicalPoint TA g Jm hu (S.parameterSubstitution (S.parameterVariable ^ n)) = S.canonicalParameter TA g Jm ^ n :=
    (congrArg (S.canonicalPoint TA g Jm hu) ((map_pow S.parameterSubstitution S.parameterVariable n).trans (congrArg (· ^ n) hs))).trans
      ((map_pow (S.canonicalPoint TA g Jm hu) _ n).trans (congrArg (· ^ n) (canonical_point_on_parameter S TA g Jm hu)))
  exact pow_ne_zero n (canonicalParameter_ne_zero S TA g Jm hu) (e'.symm.trans e)

private theorem chartDilatation_clear_denominators (h : MvPolynomial (Fin S.L) k) (a : S.chartDilatation h) :
    ∃ (n n' : ℕ) (p : S.ParameterPolynomialRing), a * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (S.parameterVariable ^ n))) * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h ^ n'))) = (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) := by
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
    (a : Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
  obtain ⟨n, hn⟩ := s.2
  replace hn : (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ^ n = (s : S.LocalizedParameterRing h) := hn
  obtain ⟨⟨p, s'⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.rename (Sum.inl : Fin S.L → Fin S.L ⊕ Unit) h)) x
  obtain ⟨n', hn'⟩ := s'.2
  replace hn' : (MvPolynomial.rename (Sum.inl : Fin S.L → Fin S.L ⊕ Unit) h) ^ n' = (s' : S.ParameterPolynomialRing) := hn'
  refine ⟨n, n', p, ?_⟩
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [map_pow (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable n, hn, hx, ← map_mul, hn', hp]

private theorem coordinateFieldMap_toField_C_algebraMap (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    S.coordinateFieldMap TA g Jm hu hinj (toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)))) = S.canonicalPoint TA g Jm hu (S.parameterSubstitution p) :=
  (congrArg (S.coordinateFieldMap TA g Jm hu hinj) (toField_C_algebraMap S hh p)).trans
    (canonicalPoint_parameterSubstitution S TA g Jm hu hinj p).symm

private theorem lift_C_algebraMap (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ) (p : S.ParameterPolynomialRing) :
    IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)))) = S.canonicalPoint TA g Jm hu (S.parameterSubstitution p) :=
  (congrArg (IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh)) (hφ.1 p)).trans (IsLocalization.Away.lift_eq _ _ _)

private theorem coordinateFieldMap_toField_C_mul (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (a : S.chartDilatation h) (n n' : ℕ) (p : S.ParameterPolynomialRing)
    (e : a * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (S.parameterVariable ^ n))) * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h ^ n'))) = (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) :
    S.coordinateFieldMap TA g Jm hu hinj (toField hh (MvPolynomial.C a)) * (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (S.parameterVariable ^ n)) *
      S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h ^ n'))) = S.canonicalPoint TA g Jm hu (S.parameterSubstitution p) := by
  have h1 := congrArg (fun w => S.coordinateFieldMap TA g Jm hu hinj (toField hh (MvPolynomial.C w))) e
  simp only [map_mul] at h1
  exact (mul_assoc _ _ _).symm.trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
    (coordinateFieldMap_toField_C_algebraMap S TA g Jm hu hinj hh _))
    (coordinateFieldMap_toField_C_algebraMap S TA g Jm hu hinj hh _)).symm.trans
    (h1.trans (coordinateFieldMap_toField_C_algebraMap S TA g Jm hu hinj hh _)))

private theorem lift_C_mul (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ) (a : S.chartDilatation h) (n n' : ℕ) (p : S.ParameterPolynomialRing)
    (e : a * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (S.parameterVariable ^ n))) * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h ^ n'))) = (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) :
    IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ (MvPolynomial.C a)) * (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (S.parameterVariable ^ n)) *
      S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h ^ n'))) = S.canonicalPoint TA g Jm hu (S.parameterSubstitution p) := by
  have h2 := congrArg (fun w => IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ (MvPolynomial.C w))) e
  simp only [map_mul] at h2
  exact (mul_assoc _ _ _).symm.trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
    (lift_C_algebraMap S TA g Jm hu hinj hh hφ _)) (lift_C_algebraMap S TA g Jm hu hinj hh hφ _)).symm.trans
    (h2.trans (lift_C_algebraMap S TA g Jm hu hinj hh hφ _)))

private theorem canonicalPoint_substitution_rename_inl_pow_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) {h : MvPolynomial (Fin S.L) k}
    (hh : S.baseEmbedding h ≠ 0) (n : ℕ) :
    S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h ^ n)) ≠ 0 := by
  intro e
  have e' : S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h ^ n)) =
      S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) ^ n :=
    (congrArg (S.canonicalPoint TA g Jm hu) (map_pow S.parameterSubstitution _ n)).trans (map_pow (S.canonicalPoint TA g Jm hu) _ n)
  exact pow_ne_zero n (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh).ne_zero (e'.symm.trans e)

private theorem canonical_psi_compatible_C (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ) (a : S.chartDilatation h) :
    S.coordinateFieldMap TA g Jm hu hinj (toField hh (MvPolynomial.C a)) = IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ (MvPolynomial.C a)) := by
  exact (chartDilatation_clear_denominators S h a).elim fun n hn => hn.elim fun n' hn' => hn'.elim fun p e =>
    mul_right_cancel₀ (mul_ne_zero (canonicalPoint_substitution_parameter_pow_ne_zero S TA g Jm hu n)
      (canonicalPoint_substitution_rename_inl_pow_ne_zero S TA g Jm hu hinj hh n'))
      ((coordinateFieldMap_toField_C_mul S TA g Jm hu hinj hh a n n' p e).trans
        (lift_C_mul S TA g Jm hu hinj hh hφ a n n' p e).symm)

theorem canonical_psi_compatible (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ) (z : S.DilatationPolynomialRing h) :
    S.coordinateFieldMap TA g Jm hu hinj (toField hh z) = IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ z) := by
  have hTX : ∀ j, toField hh (MvPolynomial.X j) = S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
    intro j
    simp only [toField, MvPolynomial.eval₂Hom_X']
  have hX1 : ∀ j, S.coordinateFieldMap TA g Jm hu hinj (toField hh (MvPolynomial.X j)) = S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inr j))) :=
    fun j => (congrArg (S.coordinateFieldMap TA g Jm hu hinj) (hTX j)).trans ((coordinateFieldMap_algebraMap_X S TA g Jm hu hinj _).trans
      ((coordinate_image_on_coordinates S TA g Jm hu j).trans (canonical_point_on_coordinates S TA g Jm hu j).symm))
  have hX2 : ∀ j, IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh) (φ (MvPolynomial.X j)) = S.canonicalPoint TA g Jm hu (MvPolynomial.X (some (Sum.inr j))) :=
    fun j => (congrArg (IsLocalization.Away.lift _ (S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh)) (hφ.2 j)).trans (IsLocalization.Away.lift_eq _ _ _)
  induction z using MvPolynomial.induction_on with
  | C a => exact canonical_psi_compatible_C S TA g Jm hu hinj hh hφ a
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | mul_X p₁ j hp₁ => simp only [map_mul, hp₁, hX1, hX2]

theorem canonicalPoint_rename_inl_eq_psi (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (h : MvPolynomial (Fin S.L) k) :
    S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) = S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding h) := by
  exact canonicalPoint_substitution_rename_inl S TA g Jm hu hinj h

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
