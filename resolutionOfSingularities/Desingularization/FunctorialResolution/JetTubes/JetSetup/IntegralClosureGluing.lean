import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartValuations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ValuationsAgree
import Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing.ValuationSubalgebras
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.DescendedIdeals
import Desingularization.FunctorialResolution.FormalTubes.DilatationUniversality
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem closureToFunctionField_parameter {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b) = S.tCoordinate := by
  show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
  rw [localizedRingToField_algebraMap, toField_parameter]

private theorem closureToFunctionField_toNormalizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (z : S.DilatationPolynomialRing h) : blowupRingToField hh 𝔞 b hb (S.toNormalizedChart h 𝔞 b z) = toField hh z :=
  localizedRingToField_algebraMap hh b hb z

private theorem closureToFunctionField_algebraMap {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (c : k) : blowupRingToField hh 𝔞 b hb (algebraMap k (S.normalizedChart h 𝔞 b) c) = algebraMap k S.AmbientFunctionField c := by
  show localizedRingToField hh b hb ((algebraMap k (S.normalizedChart h 𝔞 b) c : S.normalizedChart h 𝔞 b) : S.ParameterAwayLocalization h b) = _
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply k (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b), localizedRingToField_algebraMap]
  exact ChartPoints.toFunctionField_algebraMap hh c

private def closureToSubalgebra {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) {P : Subalgebra k S.AmbientFunctionField} (hP : idealBlowupChart hh 𝔞 b ≤ P) : S.normalizedChart h 𝔞 b →ₐ[k] P where
  toFun z := ⟨blowupRingToField hh 𝔞 b hb z, hP (blowupRingToField_mem hh 𝔞 b hb z)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext ((blowupRingToField hh 𝔞 b hb).map_add x y)
  commutes' c := Subtype.ext (closureToFunctionField_algebraMap hh 𝔞 b hb c)

private theorem closureToSubalgebra_val {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) {P : Subalgebra k S.AmbientFunctionField} (hP : idealBlowupChart hh 𝔞 b ≤ P) (z : S.normalizedChart h 𝔞 b) :
    (closureToSubalgebra hh 𝔞 b hb hP z : S.AmbientFunctionField) = blowupRingToField hh 𝔞 b hb z := rfl

private theorem chartPointSubalgebra_le_closurePointSubalgebra {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    localizedChart hh b ≤ idealBlowupChart hh 𝔞 b := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.le_normalizedBlowupChart _ _ _

private theorem gj_D0p_chart [Desingularization.PerfectBaseField k] {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) : Desingularization.LogRegularModels.IsAffineChart (idealBlowupChart hh 𝔞 b) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hN : S.baseEmbedding h ∈ S.normalizedBaseAlgebra := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ (S.embed_mem_ambient h)
  have hm : toField hh b ∈ Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun _ hy => Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ hy))
      (toField_mem_localizedAmbient hh b)
  have hX : Desingularization.LogRegularModels.IsAffineChart (localizedChart hh b) := (hB.away_chart (hB.away_chart S.isChart_base hN hh).1 hm hb).1
  have hsub : toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)) ⊆ localizedChart hh b := by
    rintro _ ⟨z, -, rfl⟩
    exact toField_mem_localizedChart hh b z
  obtain ⟨G, -, hGf, hGe⟩ := hB.fin_span (hB.chart hX).1 hsub
  have e : idealBlowupChart hh 𝔞 b = Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (localizedChart hh b) (insert (S.tCoordinate ^ S.innerBound) G) (S.tCoordinate ^ S.innerBound) := by
    unfold idealBlowupChart
    refine blowupChart_congr ?_
    rw [Set.insert_eq, Set.insert_eq]
    exact span_union_congr rfl hGe.symm
  rw [e]
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart hX (hGf.insert _)).1

set_option maxHeartbeats 800000 in
private theorem point_lies_over (hL62 : S.SmoothChartsExist)
    {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0) (hhB : h ∈ S.quotientIdealA)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} (hL' : S.IsCoordinateCompatible h' φ')
    (b : S.DilatationPolynomialRing h) (b' : S.DilatationPolynomialRing h') {P : Subalgebra k S.AmbientFunctionField} (hX1 : localizedChart hh b ≤ P) (hX2 : localizedChart hh' b' ≤ P)
    (hTP : S.tCoordinate ∈ P) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (yP : HahnArc k κ P ⟨S.tCoordinate, hTP⟩) :
    ∃ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
      (hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')))),
      (∀ z, (IsLocalization.Away.lift _ hu).comp φ z = yP.toAlgHom ⟨toField hh z, hX1 (toField_mem_localizedChart hh b z)⟩) ∧
      ∀ z, (IsLocalization.Away.lift _ hu').comp φ' z = yP.toAlgHom ⟨toField hh' z, hX2 (toField_mem_localizedChart hh' b' z)⟩ := by
  refine (S.exists_lift_of_smooth smoothLiftingAlongComplete hL62 hhB hL hκ
    ((yP.toAlgHom.comp (Subalgebra.inclusion hX1)).comp (ChartPoints.patchRestriction hh b))).elim fun ξ h0 => ?_
  have hu := h0.1
  have hl := h0.2
  have hξ : ∀ z, (IsLocalization.Away.lift _ hu).comp φ z = yP.toAlgHom ⟨toField hh z, hX1 (toField_mem_localizedChart hh b z)⟩ :=
    fun z => by
      rw [RingHom.congr_fun hl z]
      show yP.toAlgHom (Subalgebra.inclusion hX1 (ChartPoints.patchRestriction hh b z)) = _
      exact congrArg yP.toAlgHom (Subtype.ext (ChartPoints.patchRestriction_val hh b z))
  have hc := chart_valuations_compatible yP.toAlgHom hh hh' b b' hX1 hX2 hTP yP.parameter_ne_zero hL hL' ξ hu hξ
  exact ⟨ξ, hu, hc.1, hξ, hc.2⟩

set_option maxHeartbeats 800000 in
private theorem point_subalgebra_le (hL62 : S.SmoothChartsExist)
    {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0) (hhB : h ∈ S.quotientIdealA)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} (hL' : S.IsCoordinateCompatible h' φ')
    {𝔞 : Ideal (S.DilatationPolynomialRing h)} {b : S.DilatationPolynomialRing h} (hb : toField hh b ≠ 0)
    {𝔞' : Ideal (S.DilatationPolynomialRing h')} {b' : S.DilatationPolynomialRing h'} (hb' : toField hh' b' ≠ 0)
    (I1 : Ideal (S.normalizedChart h 𝔞 b)) (I2 : Ideal (S.normalizedChart h' 𝔞' b'))
    (hval : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (y1 : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (y2 : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
        (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
        (hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')))),
        (∀ z, y1.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
        (∀ z, y2.toAlgHom (S.toNormalizedChart h' 𝔞' b' z) = (IsLocalization.Away.lift _ hu').comp φ' z) →
        supNorm y1 (I1 : Set (S.normalizedChart h 𝔞 b)) ≤ supNorm y2 (I2 : Set (S.normalizedChart h' 𝔞' b')))
    {P : Subalgebra k S.AmbientFunctionField} (h1P : idealBlowupChart hh 𝔞 b ≤ P) (h2P : idealBlowupChart hh' 𝔞' b' ≤ P) (hTP : S.tCoordinate ∈ P)
    (hT1 : closureToSubalgebra hh 𝔞 b hb h1P (S.normalizedChartParameter h 𝔞 b) = ⟨S.tCoordinate, hTP⟩)
    (hT2 : closureToSubalgebra hh' 𝔞' b' hb' h2P (S.normalizedChartParameter h' 𝔞' b') = ⟨S.tCoordinate, hTP⟩)
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (yP : HahnArc k κ P ⟨S.tCoordinate, hTP⟩) :
    supNorm (SmoothCoverDescent.pointComp (closureToSubalgebra hh 𝔞 b hb h1P) hT1 yP) (I1 : Set (S.normalizedChart h 𝔞 b)) ≤
      supNorm (SmoothCoverDescent.pointComp (closureToSubalgebra hh' 𝔞' b' hb' h2P) hT2 yP) (I2 : Set (S.normalizedChart h' 𝔞' b')) := by
  refine (point_lies_over hL62 hh hh' hhB hL hL' b b' ((chartPointSubalgebra_le_closurePointSubalgebra hh 𝔞 b).trans h1P)
    ((chartPointSubalgebra_le_closurePointSubalgebra hh' 𝔞' b').trans h2P) hTP hκ yP).elim fun ξ h0 => ?_
  obtain ⟨hu, hu', hξ, hξ'⟩ := h0
  refine hval κ hκ _ _ ξ hu hu' (fun z => ?_) (fun z => ?_)
  · exact (SmoothCoverDescent.pointComp_apply _ _ _ _).trans ((congrArg yP.toAlgHom (Subtype.ext ((closureToSubalgebra_val hh 𝔞 b hb h1P _).trans
      (closureToFunctionField_toNormalizedChart hh 𝔞 b hb z)))).trans (hξ z).symm)
  · exact (SmoothCoverDescent.pointComp_apply _ _ _ _).trans ((congrArg yP.toAlgHom (Subtype.ext ((closureToSubalgebra_val hh' 𝔞' b' hb' h2P _).trans
      (closureToFunctionField_toNormalizedChart hh' 𝔞' b' hb' z)))).trans (hξ' z).symm)

set_option maxHeartbeats 800000 in
private theorem integralClosure_gluing_side [Desingularization.PerfectBaseField k] (hDI : S.BlowupRingEmbeds) (hL62 : S.SmoothChartsExist)
    {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0) (hhB : h ∈ S.quotientIdealA)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} (hL' : S.IsCoordinateCompatible h' φ')
    {𝔞 : Ideal (S.DilatationPolynomialRing h)} {b : S.DilatationPolynomialRing h} (hb : toField hh b ≠ 0)
    {𝔞' : Ideal (S.DilatationPolynomialRing h')} {b' : S.DilatationPolynomialRing h'} (hb' : toField hh' b' ≠ 0)
    (I1 : Ideal (S.normalizedChart h 𝔞 b)) (I2 : Ideal (S.normalizedChart h' 𝔞' b')) (n : ℕ)
    (hI1 : S.normalizedChartParameter h 𝔞 b ^ n ∈ I1) (hI2 : S.normalizedChartParameter h' 𝔞' b' ^ n ∈ I2)
    (hic2 : Desingularization.FunctorialResolution.Ingredients.integralClosureSet I2 = (I2 : Set (S.normalizedChart h' 𝔞' b')))
    (hval : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (y1 : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (y2 : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
        (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
        (hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')))),
        (∀ z, y1.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
        (∀ z, y2.toAlgHom (S.toNormalizedChart h' 𝔞' b' z) = (IsLocalization.Away.lift _ hu').comp φ' z) →
        supNorm y1 (I1 : Set (S.normalizedChart h 𝔞 b)) ≤ supNorm y2 (I2 : Set (S.normalizedChart h' 𝔞' b')))
    {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (idealBlowupChart hh 𝔞 b)) (hR' : R ∈ _root_.Desingularization.LogRegularModels.spec (idealBlowupChart hh' 𝔞' b')) :
    _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh 𝔞 b hb '' (I1 : Set (S.normalizedChart h 𝔞 b))) ⊆
      _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh' 𝔞' b' hb' '' (I2 : Set (S.normalizedChart h' 𝔞' b'))) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  refine IntegralClosureGluing.integralClosure_span_subset_of_common_chart hB (gj_D0p_chart hh 𝔞 b hb) (gj_D0p_chart hh' 𝔞' b' hb') hR hR' ?_ ?_
  · have hDI' := hDI h' hh' 𝔞' b' hb'
    have hinj := hDI'.1
    have hrange := hDI'.2
    let ψ : S.normalizedChart h' 𝔞' b' →+* idealBlowupChart hh' 𝔞' b' :=
      (blowupRingToField hh' 𝔞' b' hb').codRestrict (idealBlowupChart hh' 𝔞' b').toSubsemiring (blowupRingToField_mem hh' 𝔞' b' hb')
    have hψ : ∀ w, (ψ w : S.AmbientFunctionField) = blowupRingToField hh' 𝔞' b' hb' w := fun w => rfl
    have hbij : Function.Bijective ψ := by
      refine ⟨fun x y hxy => hinj ((hψ x).symm.trans ((congrArg Subtype.val hxy).trans (hψ y))), fun c => ?_⟩
      have hc : (c : S.AmbientFunctionField) ∈ Set.range (blowupRingToField hh' 𝔞' b' hb') := by rw [hrange]; exact c.2
      obtain ⟨z, hz⟩ := hc
      exact ⟨z, Subtype.ext ((hψ z).trans hz)⟩
    have himg : (fun w => (ψ w : S.AmbientFunctionField)) '' (I2 : Set (S.normalizedChart h' 𝔞' b')) =
        blowupRingToField hh' 𝔞' b' hb' '' (I2 : Set (S.normalizedChart h' 𝔞' b')) := Set.image_congr (fun w _ => hψ w)
    have := IntegralClosureGluing.integralClosure_subset_span_of_integrallyClosed hB (fun x hx => (gj_D0p_chart hh' 𝔞' b' hb').2.2 x hx) ψ hbij I2 hic2
    exact Eq.mp (congrArg (fun X => _root_.Desingularization.LogRegularModels.integralClosureIdeal (idealBlowupChart hh' 𝔞' b') X ⊆ _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh' 𝔞' b') X) himg) this
  · intro P hP h1P h2P _
    have hTP : S.tCoordinate ∈ P := (chartPointSubalgebra_le_closurePointSubalgebra hh 𝔞 b).trans h1P (by rw [← toField_parameter hh]; exact toField_mem_localizedChart hh b _)
    have hT1 : closureToSubalgebra hh 𝔞 b hb h1P (S.normalizedChartParameter h 𝔞 b) = ⟨S.tCoordinate, hTP⟩ :=
      Subtype.ext ((closureToSubalgebra_val hh 𝔞 b hb h1P _).trans (closureToFunctionField_parameter hh 𝔞 b hb))
    have hT2 : closureToSubalgebra hh' 𝔞' b' hb' h2P (S.normalizedChartParameter h' 𝔞' b') = ⟨S.tCoordinate, hTP⟩ :=
      Subtype.ext ((closureToSubalgebra_val hh' 𝔞' b' hb' h2P _).trans (closureToFunctionField_parameter hh' 𝔞' b' hb'))
    have hv := IntegralClosureGluing.valuation_subalgebras_agree hB hP (T := ⟨S.tCoordinate, hTP⟩) (fun e => S.parameter_ne_zero (congrArg Subtype.val e))
      (closureToSubalgebra hh 𝔞 b hb h1P) (closureToSubalgebra hh' 𝔞' b' hb' h2P) hT1 hT2 I1 I2 n hI1 hI2
      (fun κ _ _ hκ yP => point_subalgebra_le hL62 hh hh' hhB hL hL' hb hb' I1 I2 hval h1P h2P hTP hT1 hT2 hκ yP)
    have e1 : (fun w => (closureToSubalgebra hh 𝔞 b hb h1P w : S.AmbientFunctionField)) '' (I1 : Set (S.normalizedChart h 𝔞 b)) =
        blowupRingToField hh 𝔞 b hb '' (I1 : Set (S.normalizedChart h 𝔞 b)) := Set.image_congr (fun w _ => closureToSubalgebra_val hh 𝔞 b hb h1P w)
    have e2 : (fun w => (closureToSubalgebra hh' 𝔞' b' hb' h2P w : S.AmbientFunctionField)) '' (I2 : Set (S.normalizedChart h' 𝔞' b')) =
        blowupRingToField hh' 𝔞' b' hb' '' (I2 : Set (S.normalizedChart h' 𝔞' b')) :=
      Set.image_congr (fun w _ => closureToSubalgebra_val hh' 𝔞' b' hb' h2P w)
    exact Eq.mp (congrArg₂ (fun X Y => X ⊆ _root_.Desingularization.LogRegularModels.integralClosureIdeal P Y) e1 e2) hv

theorem integral_closures_glue (hDI : S.BlowupRingEmbeds) : S.FactorSpansAgree := by
  have : PerfectField k := S.perfectField
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  intro T6 hL62 h h' hh hh' hhB hhB' φ φ' hL hL' 𝔞 𝔟 𝔞' 𝔟' _ _ hch hch' b hb𝔟 b' hb𝔟' hb hb' n n' jj nf jj' nf'
    hJ hJ' R hR hR'
  have hv : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (y1 : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (y2 : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
        (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
        (hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')))),
        (∀ z, y1.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
        (∀ z, y2.toAlgHom (S.toNormalizedChart h' 𝔞' b' z) = (IsLocalization.Away.lift _ hu').comp φ' z) →
        supNorm y1 (jj : Set (S.normalizedChart h 𝔞 b)) = supNorm y2 (jj' : Set (S.normalizedChart h' 𝔞' b')) ∧
          supNorm y1 (nf : Set (S.normalizedChart h 𝔞 b)) = supNorm y2 (nf' : Set (S.normalizedChart h' 𝔞' b')) :=
    fun κ _ _ hκ y1 y2 ξ hu hu' hc1 hc2 => valuations_agree T6 hL (hch φ hL) hb𝔟 hJ hJ' hκ y1 y2 ξ hu hu' hc1 hc2
  have p1 : S.normalizedChartParameter h 𝔞 b ^ (n + n') ∈ jj := Ideal.pow_mem_of_pow_mem _ hJ.1 (Nat.le_add_right n n')
  have p2 : S.normalizedChartParameter h' 𝔞' b' ^ (n + n') ∈ jj' := Ideal.pow_mem_of_pow_mem _ hJ'.1 (Nat.le_add_left n' n)
  have p3 : S.normalizedChartParameter h 𝔞 b ^ (n + n') ∈ nf := Ideal.pow_mem_of_pow_mem _ hJ.2.1 (Nat.le_add_right n n')
  have p4 : S.normalizedChartParameter h' 𝔞' b' ^ (n + n') ∈ nf' := Ideal.pow_mem_of_pow_mem _ hJ'.2.1 (Nat.le_add_left n' n)
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · exact integralClosure_gluing_side hDI hL62 hh hh' hhB hL hL' hb hb' jj jj' (n + n') p1 p2 hJ'.2.2.1
      (fun κ _ _ hκ y1 y2 ξ hu hu' hc1 hc2 => (hv κ hκ y1 y2 ξ hu hu' hc1 hc2).1.le) hR hR'
  · exact integralClosure_gluing_side hDI hL62 hh' hh hhB' hL' hL hb' hb jj' jj (n + n') p2 p1 hJ.2.2.1
      (fun κ _ _ hκ y2 y1 ξ hu' hu hc2 hc1 => (hv κ hκ y1 y2 ξ hu hu' hc1 hc2).1.ge) hR' hR
  · exact integralClosure_gluing_side hDI hL62 hh hh' hhB hL hL' hb hb' nf nf' (n + n') p3 p4 hJ'.2.2.2.1
      (fun κ _ _ hκ y1 y2 ξ hu hu' hc1 hc2 => (hv κ hκ y1 y2 ξ hu hu' hc1 hc2).2.le) hR hR'
  · exact integralClosure_gluing_side hDI hL62 hh' hh hhB' hL' hL hb' hb nf' nf (n + n') p4 p3 hJ.2.2.2.1
      (fun κ _ _ hκ y2 y1 ξ hu' hu hc2 hc1 => (hv κ hκ y1 y2 ξ hu hu' hc1 hc2).2.ge) hR' hR

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
