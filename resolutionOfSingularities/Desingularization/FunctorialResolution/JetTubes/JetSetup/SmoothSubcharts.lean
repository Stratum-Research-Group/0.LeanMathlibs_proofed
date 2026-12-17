import Desingularization.FunctorialResolution.JetTubes.JetSetup.CanonicalRings
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FunctionFieldRanges
import Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.ChartLocalizations
import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.Denominators
import Desingularization.FunctorialResolution.JetTubes.GroupCoordinateRings.FinitenessAndNormality
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CenterGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchDenominators
import Desingularization.FunctorialResolution.GroupoidSmoothness.PowerSubalgebra
import Desingularization.FunctorialResolution.PluckerQuotient.QuotientRing
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations

noncomputable section

namespace ChartImageFiniteness

variable {k R L : Type u} [Field k] [CommRing R] [Algebra k R] [Field L] [Algebra k L]

theorem mem_away_range_iff_lift (χ : R →ₐ[k] L) (s : R) (hs : IsUnit (χ s)) (y : L) :
    y ∈ Desingularization.SemistableReduction.BirationalAlgebra.away χ.range (χ s) ↔ ∃ c, IsLocalization.Away.lift (S := Localization.Away s) s hs c = y := by
  let β : Localization.Away s →+* L := IsLocalization.Away.lift s hs
  have hcomm : ∀ r : k, β (algebraMap k (Localization.Away s) r) = algebraMap k L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply k R (Localization.Away s)]
    exact (IsLocalization.Away.lift_eq _ _ _).trans (χ.commutes r)
  have e := AwayCovers.range_eq_away χ hs.ne_zero (AlgHom.mk β hcomm) (fun x => IsLocalization.Away.lift_eq s hs x)
  exact ⟨fun hy => (SetLike.ext_iff.1 e y).2 hy, fun hc => (SetLike.ext_iff.1 e y).1 hc⟩

variable {K' : Type u} [Field K'] [Algebra k K']

theorem fg_blowupChart_image (Ψ : K' →ₐ[k] L) (A : Subalgebra k L) (s : K') (hA : (Desingularization.LogRegularModels.normalization A).FG) :
    (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A (Ψ '' ∅) (Ψ s)).FG := by
  rw [Set.image_empty, FieldMembership.normalizedBlowupChart_empty]
  exact hA

theorem blowupChart_image_le (Ψ : K' →ₐ[k] L) {A R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (hA : A ≤ R) (s : K') :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A (Ψ '' ∅) (Ψ s) ≤ R :=
  SmoothRestriction.normalizedBlowupChart_le_of hR hA (fun x hx => absurd hx (by rw [Set.image_empty]; exact Set.notMem_empty x))

theorem smooth_restriction_of_eq (Ψ : K' →ₐ[k] L) {A B : Subalgebra k K'} (e : A = B) {X : Subalgebra k L}
    (h : ∃ hh : ∀ x ∈ A, Ψ x ∈ X, (SmoothRestriction.restrictMap Ψ A X hh).Smooth) :
    ∃ hh : ∀ x ∈ B, Ψ x ∈ X, (SmoothRestriction.restrictMap Ψ B X hh).Smooth := by
  subst e
  exact h

end ChartImageFiniteness

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra
attribute [local instance high] framePolySelfAction frameChartSelfAction

private theorem coordinateAlgebra_finiteType : Algebra.FiniteType k S.ParameterRing := by
  haveI := S.perfectField
  haveI := S.p_prime
  haveI := S.charP
  haveI := S.finiteType
  have h1 := Desingularization.FunctorialResolution.GroupoidSmoothness.finiteType_powerSubalgebra k S.p Q.baseIdeal S.e
  rw [← S.q_eq] at h1
  haveI := h1
  haveI : Algebra.FiniteType k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) := inferInstance
  exact Algebra.FiniteType.trans (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) inferInstance inferInstance

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

set_option synthInstance.maxHeartbeats 1600000 in
private lemma smoothSubchart_fg [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) : (S.canonicalRing TA g Jm hu).FG := by
  haveI := S.coordinateAlgebra_finiteType
  have h := (Algebra.FiniteType.out : (⊤ : Subalgebra k S.ParameterRing).FG).map (S.canonicalPoint TA g Jm hu)
  rwa [Algebra.map_top] at h

set_option synthInstance.maxHeartbeats 1600000 in
private lemma chartRing_normal [IsDomain (S.FrameChartAlgebra TA g Jm)] [IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm)] (w : S.FrameChartAlgebra TA g Jm) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (S.chartRing TA g Jm w) :=
  ChartLocalizations.normal_away_range w

variable {S}

set_option synthInstance.maxHeartbeats 1600000 in
theorem smooth_subchart_exists (D : S.PatchAtlas) : S.SmoothSubchartExists D := by
  intro hL62 _hG _hFits _hCov i j a' b' h₁ h₂ TA g Jm _hg _ hu hinj a hPD w _hw hfw hhc hbc
  haveI := S.perfectField
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  refine hPD.elim fun h hPD => ?_
  refine hPD.elim fun hh hPD => ?_
  refine hPD.elim fun _φ hPD => ?_
  refine hPD.elim fun _𝔞 hPD => ?_
  refine hPD.elim fun _𝔟 hPD => ?_
  refine hPD.elim fun b hPD => ?_
  refine hPD.elim fun hb hPD => ?_
  refine hPD.elim fun _n hPD => ?_
  refine hPD.elim fun _jj hPD => ?_
  refine hPD.elim fun _nf hP => ?_
  have hA := hP.1
  have hhc' := hP.2.2.2.2.2.2.1
  have hbc' := hP.2.2.2.2.2.2.2.1
  have hX0 := hP.2.2.2.2.2.2.2.2.1
  refine (hL62.1 h hA).elim fun φ' hφ' => ?_
  have hφ : S.IsCoordinateCompatible h φ' := ⟨hφ'.1, hφ'.2.1⟩
  have hsm := hφ'.2.2.1
  have hδ := S.canonical_delta_ne_zero TA g Jm
  have hχu := S.canonicalPoint_rename_inl_isUnit TA g Jm hu hinj hh
  have hβinj : Function.Injective (IsLocalization.Away.lift (S := Localization.Away
      (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ hχu) :=
    FieldMembership.away_lift_injective (S.canonicalPoint TA g Jm hu : S.ParameterRing →+* S.FrameChartField TA g Jm) (S.canonicalPoint_injective TA g Jm hu hδ) _ hχu
  have hβR : ∀ y, y ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu) (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) ↔
      ∃ c, IsLocalization.Away.lift (S := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ hχu c = y :=
    fun y => JetTubes.ChartImageFiniteness.mem_away_range_iff_lift (S.canonicalPoint TA g Jm hu) _ hχu y
  have hαR : ∀ x, x ∈ localizedAmbient (S := S) h ↔ ∃ z, toField hh z = x := mem_affineChartAlgebra_iff hh
  have hmem1 : ∀ x ∈ localizedAmbient (S := S) h, S.coordinateFieldMap TA g Jm hu hinj x ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu) (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
    intro x hx
    refine ((hαR x).1 hx).elim fun z hz => ?_
    subst hz
    exact (hβR _).2 ⟨φ' z, (S.canonical_psi_compatible TA g Jm hu hinj hh hφ z).symm⟩
  have hsm1 := FieldMembership.restrict_smooth_of_iso (S.coordinateFieldMap TA g Jm hu hinj) hmem1 (toField hh) (JetTubes.ChartNormalization.toFunctionField_injective hh) hαR _
    hβinj hβR φ' hsm (fun z => S.canonical_psi_compatible TA g Jm hu hinj hh hφ z)
  have hsm2 := SmoothRestriction.away_restrict_smooth (S.coordinateFieldMap TA g Jm hu hinj) hmem1 hsm1 (toField_mem_localizedAmbient hh b) hb
  have hu2 : S.canonicalMonomial TA g Jm ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu) (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
      (S.coordinateFieldMap TA g Jm hu hinj (toField hh b)) :=
    SmoothRestriction.le_away _ _ (SmoothRestriction.le_away _ _ (S.canonicalMonomial_mem_canonicalRing TA g Jm hu))
  have hsm3 := FieldMembership.restrict_smooth_away_right (S.coordinateFieldMap TA g Jm hu hinj) _ hsm2 hu2 (S.canonicalMonomial_ne_zero TA g Jm)
  have hA0R0 : S.baseAlgebra ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b) :=
    le_trans (ambient_le_localizedAmbient h) (SmoothRestriction.le_away _ _)
  have hFG0 : (Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b)).FG := GroupCoordinateRings.fg_away (GroupCoordinateRings.fg_away (fg_baseAlgebra (S := S)) _) _
  have hFr0 : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b)) := SmoothRestriction.isFrac_mono (isFrac_ambient (S := S)) hA0R0
  have hRX3 : S.canonicalRing TA g Jm hu ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu)
      (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))) (S.canonicalMonomial TA g Jm) :=
    le_trans (SmoothRestriction.le_away _ _) (le_trans (SmoothRestriction.le_away _ _) (SmoothRestriction.le_away _ _))
  have hFr3 := SmoothRestriction.isFrac_mono (S.isFrac_canonicalRing TA g Jm hu) hRX3
  have hFG3 := GroupCoordinateRings.fg_away (GroupCoordinateRings.fg_away (GroupCoordinateRings.fg_away (S.smoothSubchart_fg TA g Jm hu) (S.canonicalPoint TA g Jm hu
    (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))) (S.canonicalMonomial TA g Jm)
  have hbs := SmoothRestriction.normalizedBlowupChart_restrict_smooth (S.coordinateFieldMap TA g Jm hu hinj) hFG0 hFr0 hFr3 _ hsm3
    (S := (∅ : Set S.AmbientFunctionField)) (Set.empty_subset _) (one_mem _) one_ne_zero
  have hNX0 : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (localizedChart hh b) := (JetSetup.isChart_localizedChart hh b hb).2.2
  have hbX0 : (toField hh b)⁻¹ ∈ localizedChart hh b := by
    show (toField hh b)⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h)) (toField hh b)
    exact SmoothRestriction.inv_mem_away _ _
  have hR0X0 : Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b) ≤ localizedChart hh b := SmoothRestriction.away_le_of_inv_mem (localizedAmbient_le_localizedChart hh b) hbX0
  have hX0R0 : localizedChart hh b ≤ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b)) := by
    show Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h)) (toField hh b) ≤ _
    refine SmoothRestriction.away_le_of_inv_mem (SmoothRestriction.away_le_of_inv_mem ?_ ?_) ?_
    · exact SmoothRestriction.normalize_mono hA0R0
    · exact SmoothRestriction.le_normalize _ (SmoothRestriction.le_away _ _ (SmoothRestriction.inv_mem_away _ _))
    · exact SmoothRestriction.le_normalize _ (SmoothRestriction.inv_mem_away _ _)
  have hN : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.away (localizedAmbient (S := S) h) (toField hh b)) ∅ 1 = D.patchRing a :=
    (FieldMembership.normalizedBlowupChart_empty _ _).trans ((FieldMembership.normalize_eq_of_normal_between hNX0 hR0X0 hX0R0).trans hX0.symm)
  haveI hic : IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm) := (S.normalizedChart_isDomain_integrallyClosed TA g Jm inferInstance).2.1
  have hNch : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (S.chartRing TA g Jm w) := S.chartRing_normal TA g Jm w
  have hvv : (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))⁻¹ ∈ S.chartRing TA g Jm w :=
    (congrArg (fun x => x⁻¹ ∈ S.chartRing TA g Jm w)
      ((S.canonicalPoint_rename_inl_eq_psi TA g Jm hu hinj h).trans (congrArg (S.coordinateFieldMap TA g Jm hu hinj) hhc'.symm))).mpr hhc
  have hbb : (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))⁻¹ ∈ S.chartRing TA g Jm w :=
    (congrArg (fun x => (S.coordinateFieldMap TA g Jm hu hinj x)⁻¹ ∈ S.chartRing TA g Jm w) hbc').mp hbc
  have hX3ch : Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu) (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
      (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))) (S.canonicalMonomial TA g Jm) ≤ S.chartRing TA g Jm w :=
    SmoothRestriction.away_le_of_inv_mem (SmoothRestriction.away_le_of_inv_mem (SmoothRestriction.away_le_of_inv_mem (S.canonicalRing_le_of_inv_mem TA g Jm hu w hfw) hvv) hbb)
      (AwayCovers.le_away _ _ (S.inv_canonicalMonomial_mem_range TA g Jm))
  have hX3X' := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.le_normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (S.canonicalRing TA g Jm hu)
      (S.canonicalPoint TA g Jm hu (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (S.coordinateFieldMap TA g Jm hu hinj (toField hh b))) (S.canonicalMonomial TA g Jm))
    ((S.coordinateFieldMap TA g Jm hu hinj) '' ∅) (S.coordinateFieldMap TA g Jm hu hinj 1)
  refine ⟨_, ⟨?_, SmoothRestriction.isFrac_mono hFr3 hX3X', ?_, fun e => hX3X' ?_, fun z => hX3X' (hRX3 ?_), ?_, ?_⟩, ?_⟩
  · exact JetTubes.ChartImageFiniteness.fg_blowupChart_image _ _ _ (GroupCoordinateRings.fg_normalize (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) hFG3 hFr3)
  · exact JetTubes.ChartImageFiniteness.smooth_restriction_of_eq _ hN hbs
  · exact FieldMembership.away_map_mem_subalgebra (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.tubeToFraction TA g Jm) _
      (fun p => hRX3 (S.baseAlgebra_image_mem_canonicalRing TA g Jm hu p)) (SmoothRestriction.inv_mem_away _ _) (S.canonicalMonomial_ne_zero TA g Jm) e
  · exact S.variableImage_mem_canonicalRing TA g Jm hu z
  · exact hX3X' (hRX3 (S.inv_detl_mem_canonicalRing TA g Jm hu))
  · exact hX3X' (hRX3 (S.inv_baseMap_f_mem_canonicalRing TA g Jm hu))
  · exact JetTubes.ChartImageFiniteness.blowupChart_image_le _ hNch hX3ch _

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
