import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoordinateFieldMaps
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedCharts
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

namespace ChartLocalizations

section

variable {k B F : Type u} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field F] [Algebra B F]
  [Algebra k F] [IsScalarTower k B F] [IsFractionRing B F]

theorem normal_range [IsIntegrallyClosed B] : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (IsScalarTower.toAlgHom k B F).range := by
  intro x hx
  obtain ⟨p, hp, hpx⟩ := hx
  let f : B →+* (IsScalarTower.toAlgHom k B F).range := (IsScalarTower.toAlgHom k B F).rangeRestrict
  have hl : p ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact (IsScalarTower.toAlgHom k B F).rangeRestrict_surjective _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  have hc : (algebraMap (IsScalarTower.toAlgHom k B F).range F).comp f = algebraMap B F := by
    ext b
    rfl
  have hint : IsIntegral B x := ⟨q, hqm, by rw [← hc, ← Polynomial.eval₂_map, hq]; exact hpx⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).mp hint
  exact ⟨y, rfl⟩

theorem normal_away_range [IsIntegrallyClosed B] (w : B) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.SemistableReduction.BirationalAlgebra.away (IsScalarTower.toAlgHom k B F).range (IsScalarTower.toAlgHom k B F w)) :=
  ChartSubalgebras.normal_away normal_range (AlgHom.mem_range_self _ w)

theorem fg_away {A : Subalgebra k F} (hA : A.FG) (f : F) : (Desingularization.SemistableReduction.BirationalAlgebra.away A f).FG := by
  have e : Desingularization.SemistableReduction.BirationalAlgebra.away A f = A ⊔ Algebra.adjoin k {f⁻¹} := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [e]
  exact hA.sup ⟨{f⁻¹}, by rw [Finset.coe_singleton]⟩

theorem finiteType_away_range [Algebra.FiniteType k B] (w : B) :
    Algebra.FiniteType k (Desingularization.SemistableReduction.BirationalAlgebra.away (IsScalarTower.toAlgHom k B F).range (IsScalarTower.toAlgHom k B F w)) := by
  have h1 : (IsScalarTower.toAlgHom k B F).range.FG := by
    rw [← Algebra.map_top]
    exact (Algebra.FiniteType.out).map _
  exact (Subalgebra.fg_iff_finiteType _).mp (fg_away h1 _)

theorem isUnit_of_inv_mem_away {w f : B} (φ : Localization.Away w →ₐ[k] F) (hφi : Function.Injective φ)
    (hφ : ∀ b, φ (algebraMap B _ b) = algebraMap B F b)
    (hr : φ.range = Desingularization.SemistableReduction.BirationalAlgebra.away (IsScalarTower.toAlgHom k B F).range (IsScalarTower.toAlgHom k B F w))
    (hf0 : f ≠ 0)
    (hfi : (IsScalarTower.toAlgHom k B F f)⁻¹ ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away (IsScalarTower.toAlgHom k B F).range (IsScalarTower.toAlgHom k B F w)) :
    IsUnit (algebraMap B (Localization.Away w) f) := by
  obtain ⟨z, hz⟩ := (AlgHom.mem_range φ).mp (hr.ge hfi)
  have hne : algebraMap B F f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B F)).2 hf0
  have h1 : algebraMap B (Localization.Away w) f * z = 1 := by
    apply hφi
    rw [map_mul, hz, hφ, map_one]
    exact mul_inv_cancel₀ hne
  exact isUnit_iff_exists_inv.mpr ⟨z, h1⟩

end

section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem inv_ratio_eq_mul {δ b n T j₀ n₀ : L} (hδ : δ ≠ 0) (hT : T ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (hj : j₀ = δ * b) (hn₀ : n₀ = T * δ * n) : (δ / j₀ * (T * δ / n₀))⁻¹ = b * n := by
  subst hj hn₀
  field_simp

theorem inv_pow_mul_mem {P : Subalgebra k L} {a b c : L} (e₁ e₂ e₃ : ℕ) (ha : a⁻¹ ∈ P) (hb : b⁻¹ ∈ P)
    (hc : c⁻¹ ∈ P) : (a ^ e₁ * b ^ e₂ * c ^ e₃)⁻¹ ∈ P := by
  rw [mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow]
  exact P.mul_mem (P.mul_mem (P.pow_mem ha _) (P.pow_mem hb _)) (P.pow_mem hc _)

theorem inv_map_mem {K : Type u} [Field K] [Algebra k K] (Ψ : K →ₐ[k] L) {x : K} {P : Subalgebra k L}
    (h : Ψ x⁻¹ ∈ P) : (Ψ x)⁻¹ ∈ P := by
  rwa [map_inv₀] at h

end

end ChartLocalizations

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

namespace ChartMaps

theorem cover_by_comparison (D : S.PatchAtlas) (hX : S.SmoothSubchartExists D) (hBr : S.ChartComparisonProperty D) (hNx : S.NormalCoordinatesInChart) (hD0 : S.DescentCoordinatesInChart D)
    (hL : S.SmoothChartsExist) (hG : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hC : D.IsCovering)
    {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    (hg : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) [IsDomain (S.FrameChartAlgebra TA g Jm)] [hic : IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm)]
    [Algebra.FiniteType k (S.FrameChartAlgebra TA g Jm)]
    (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (hΨT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ≠ 0) (hf0 : S.frameFactor TA g Jm ≠ 0)
    (a : Fin D.numPatches) (hPD : S.IsDescentPatch D a) (w : S.FrameChartAlgebra TA g Jm) (hw0 : w ≠ 0)
    (hfi : (S.frameChartToField TA g Jm (S.frameFactor TA g Jm))⁻¹ ∈ S.chartRing TA g Jm w)
    (hhi : (S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a))⁻¹ ∈ S.chartRing TA g Jm w) (hbi : (S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a))⁻¹ ∈ S.chartRing TA g Jm w) :
    ∃ (β : Fin (D.numFittingGenerators a) → S.chartRing TA g Jm w) (ν : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a) → S.chartRing TA g Jm w)
      (X' : Subalgebra k (S.FrameChartField TA g Jm)),
      Ideal.span (Set.range fun y : Fin (D.numFittingGenerators a) × (Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) => β y.1 * ν y.2) = ⊤ ∧
      (∀ j₀ e₀, (β j₀ : S.FrameChartField TA g Jm) * ν e₀ ≠ 0) ∧
      (∀ j₀ e₀, ∀ z ∈ D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex),
        S.coordinateFieldMap TA g Jm hu hinj z ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (S.chartRing TA g Jm w) ((β j₀ : S.FrameChartField TA g Jm) * ν e₀)) ∧
      S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X' ∧ X' ≤ S.chartRing TA g Jm w ∧
      (∀ j₀ e₀, S.PatchMembership TA g Jm D (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X') ∧
      (∀ j₀ e₀, (SmoothRestriction.ChartFamilies.chartParameter D (S.coordinateFieldMap TA g Jm hu hinj) (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.discriminantInFraction TA g Jm))⁻¹ =
        (β j₀ : S.FrameChartField TA g Jm) * ν e₀) ∧
      S.discriminantInFraction TA g Jm ≠ 0 := by
  have hr : ∀ {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0), (S.awayToFractionField TA g Jm hs).range = S.chartRing TA g Jm s :=
    fun hs => S.awayToFractionField_range_eq TA g Jm hs
  have hfU : IsUnit (algebraMap (S.FrameChartAlgebra TA g Jm) (Localization.Away w) (S.frameFactor TA g Jm)) :=
    Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.isUnit_of_inv_mem_away (S.awayToFractionField TA g Jm hw0) (S.awayToFractionField_injective TA g Jm hw0) (S.awayToFractionField_algebraMap TA g Jm hw0)
      (hr hw0) hf0 hfi
  have hNx' : ∀ z ∈ S.normalizedBaseAlgebra, S.coordinateFieldMap TA g Jm hu hinj z ∈ (S.awayToFractionField TA g Jm hw0).range := fun z hz =>
    (hr hw0).ge (SmoothRestriction.away_le_of_inv_mem (AwayCovers.le_away _ _) hfi ((hr hf0).le (hNx TA g Jm hu hinj hf0 z hz)))
  have hD0c : ∀ z ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj z ∈ S.chartRing TA g Jm w := fun z hz =>
    (hr hw0).le (hD0 hL hG hF TA g Jm hu hinj hw0 hic hfU hNx' a hPD ((hr hw0).ge hhi) ((hr hw0).ge hbi) z hz)
  have hB := hBr hL hG hF hC hi hj TA g Jm hg hu hinj a hPD w hw0 hfi hhi hbi
  have hm := hB.1 hD0c
  have hXe := hX hL hG hF hC TA g Jm hg hu hinj a hPD w hw0 hfi hhi hbi
  refine hXe.elim fun X' hXX => ?_
  have h5 := ChartSubalgebras.chart_maps_into_normal_of_principal_ideals (S.coordinateFieldMap TA g Jm hu hinj) D hG a
    (Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.normal_away_range (k := k) (F := S.FrameChartField TA g Jm) w)
    (Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.finiteType_away_range (k := k) (F := S.FrameChartField TA g Jm) w) hD0c hΨT
    ⟨S.discriminantInFraction TA g Jm, S.discriminantInFraction_mem TA g Jm w⟩ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
  refine h5.elim fun β h5 => h5.elim fun ν h5 => ?_
  have hδ0 : S.discriminantInFraction TA g Jm ≠ 0 := by
    have hne : S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a ⟨0, hG.numFittingGenerators_pos a⟩) ≠ 0 := (map_ne_zero _).2 (hG.fittingGenerator_ne_zero a _)
    exact left_ne_zero_of_mul fun h => hne ((h5.1 ⟨0, hG.numFittingGenerators_pos a⟩).trans h)
  exact ⟨β, ν, X', h5.2.2.1, fun j₀ e₀ => (h5.2.2.2 j₀ e₀).1, fun j₀ e₀ => (h5.2.2.2 j₀ e₀).2.2, hXX.1, hXX.2,
    fun j₀ e₀ => hB.2 X' hXX.1 hXX.2 j₀ e₀,
    fun j₀ e₀ => Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.inv_ratio_eq_mul hδ0 (pow_ne_zero _ hΨT) (left_ne_zero_of_mul (h5.2.2.2 j₀ e₀).1)
      (right_ne_zero_of_mul (h5.2.2.2 j₀ e₀).1) (h5.1 j₀) (h5.2.1 e₀), hδ0⟩

end ChartMaps

namespace ChartMaps

theorem smooth_at_chart (D : S.PatchAtlas) (hSm : S.ChartSmoothness) (hG : D.IsAdmissible)
    {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    (hg : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) [IsDomain (S.FrameChartAlgebra TA g Jm)] (hic : IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm))
    (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
    (heeT : S.tubeToFraction TA g Jm TA.embeddingData.parameter = S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate) (hδ0 : S.discriminantInFraction TA g Jm ≠ 0)
    (a : Fin D.numPatches) (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) (X' : Subalgebra k (S.FrameChartField TA g Jm))
    (hP : S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X') (hY7 : S.PatchMembership TA g Jm D (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X')
    (w s : S.FrameChartAlgebra TA g Jm) (hs : s ≠ 0) (hXle : X' ≤ S.chartRing TA g Jm w) (hle : S.chartRing TA g Jm w ≤ S.chartRing TA g Jm s)
    (hRs : ∀ z ∈ D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex), S.coordinateFieldMap TA g Jm hu hinj z ∈ S.chartRing TA g Jm s)
    (hRm : ∀ z ∈ D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex), S.coordinateFieldMap TA g Jm hu hinj z ∈ (S.awayToFractionField TA g Jm hs).range)
    (bn : S.FrameChartField TA g Jm) (hbn : bn ∈ S.chartRing TA g Jm w)
    (htY : (SmoothRestriction.ChartFamilies.chartParameter D (S.coordinateFieldMap TA g Jm hu hinj) (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.discriminantInFraction TA g Jm))⁻¹ = bn)
    (e₁ e₂ e₃ n : ℕ)
    (hwe : S.frameChartToField TA g Jm w = S.frameChartToField TA g Jm (S.frameFactor TA g Jm) ^ e₁ * S.coordinateFieldMap TA g Jm hu hinj (D.firstDenominator a) ^ e₂ * S.coordinateFieldMap TA g Jm hu hinj (D.secondDenominator a) ^ e₃)
    (hsw : S.frameChartToField TA g Jm s = S.frameChartToField TA g Jm w ^ n * bn) :
    letI := (S.subalgebraToLocalization TA g Jm hu hinj (D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hs hRm).toRingHom.toAlgebra
    Algebra.Smooth (D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex)) (Localization.Away s) := by
  have hXX := hP.2.2.1.fst
  have hsub : ∀ z ∈ X', z ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D (S.coordinateFieldMap TA g Jm hu hinj) X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) :=
    fun z hz => SmoothRestriction.ChartFamilies.le_chartSubalgebra _ _ _ _ hz
  have huP : (S.frameChartToField TA g Jm w)⁻¹ ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D (S.coordinateFieldMap TA g Jm hu hinj) X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) :=
    (congrArg (fun t : S.FrameChartField TA g Jm => t⁻¹ ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D (S.coordinateFieldMap TA g Jm hu hinj) X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hwe).mpr
      (Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.inv_pow_mul_mem _ _ _ (hsub _ hP.2.2.2.2.2.2)
        (Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.inv_map_mem _ (hsub _ (hXX _ (ChartSubalgebras.le_away _ _ (ChartSubalgebras.inv_mem_away _ _)))))
        (Desingularization.FunctorialResolution.JetTubes.ChartLocalizations.inv_map_mem _ (hsub _ (hXX _ (ChartSubalgebras.inv_mem_away _ _)))))
  have ht : (SmoothRestriction.ChartFamilies.chartParameter D (S.coordinateFieldMap TA g Jm hu hinj) (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.discriminantInFraction TA g Jm))⁻¹ ∈ S.chartRing TA g Jm s :=
    (congrArg (fun t : S.FrameChartField TA g Jm => t ∈ S.chartRing TA g Jm s) htY).mpr (hle hbn)
  have hus : S.frameChartToField TA g Jm s = S.frameChartToField TA g Jm w ^ n *
      (SmoothRestriction.ChartFamilies.chartParameter D (S.coordinateFieldMap TA g Jm hu hinj) (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.discriminantInFraction TA g Jm))⁻¹ :=
    hsw.trans (congrArg (fun t : S.FrameChartField TA g Jm => S.frameChartToField TA g Jm w ^ n * t) htY.symm)
  have hfin := hSm TA g Jm hg hic D hG (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X' hP hY7 heeT hδ0 s hs
    (le_trans hXle hle) hRs ht ⟨S.frameChartToField TA g Jm w, n, huP, hus⟩
    (S.subalgebraToLocalization TA g Jm hu hinj (D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hs hRm)
    (fun z => S.awayToFractionField_subalgebraToLocalization TA g Jm hu hinj _ hs hRm z)
  exact hfin

end ChartMaps

theorem chart_property_of_components (D : S.PatchAtlas) (hFin : S.ChartFiniteType) (hCov : S.ChartCoverProperty D) (hX : S.SmoothSubchartExists D)
    (hBr : S.ChartComparisonProperty D) (hNx : S.NormalCoordinatesInChart) (hD0 : S.DescentCoordinatesInChart D) (hSm : S.ChartSmoothness) : S.HasSmoothChartCover D := by
  intro hL hG hF hC i j a' b' h₁ h₂ hi hj TA g Jm hg _ hu hinj
  have hb := S.normalizedChart_isDomain_integrallyClosed TA g Jm inferInstance
  have hic : IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm) := hb.2.1
  have hft : Algebra.FiniteType k (S.FrameChartAlgebra TA g Jm) := hFin TA g Jm hg inferInstance
  have hc := hCov hL hG hF hC TA g Jm hg hu hinj
  refine hc.elim fun N hc => hc.elim fun pa hc => hc.elim fun w hc => hc.elim fun e₁ hc =>
    hc.elim fun e₂ hc => hc.elim fun e₃ hc => ?_
  have hwx := hc.2.2
  have heeT : S.tubeToFraction TA g Jm TA.embeddingData.parameter = S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate :=
    (S.coordinateFieldMap_coordinate TA g Jm hu hinj (Sum.inr (Sum.inl ()))).symm
  have hΨT : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ≠ 0 := by
    rw [← heeT]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm))).2 hb.2.2
  have key := fun x : Fin N => JetSetup.ChartMaps.cover_by_comparison S D hX hBr hNx hD0 hL hG hF hC hi hj TA g Jm hg hu hinj hΨT hc.1
    (pa x) (hwx x).2.1 (w x) (hwx x).1 (hwx x).2.2.2.1 (hwx x).2.2.2.2.1 (hwx x).2.2.2.2.2
  choose β ν X' hspan hne hach hXP hXle hY7 htY hδ0 using key
  have hcs := AwayCovers.exists_refined_cover (S.frameChartToField TA g Jm)
    (IsFractionRing.injective (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm))
    (βι := fun x => Fin (D.numFittingGenerators (pa x))) (γι := fun x => Fin (D.numWeightedFittingGenerators (pa x)) ⊕ Fin (D.numFittingGenerators (pa x)))
    (S.tubeParameter TA g Jm) w hc.2.1 (fun x => (hwx x).1) (fun x => S.chartRing TA g Jm (w x)) (fun x => le_refl _) β ν hspan hne
  refine hcs.elim fun mm hcs => hcs.elim fun s hcs => ?_
  have e := (Fintype.equivFin (Σ x : Fin N, Fin (D.numFittingGenerators (pa x)) × (Fin (D.numWeightedFittingGenerators (pa x)) ⊕ Fin (D.numFittingGenerators (pa x))))).symm
  have hsne : ∀ m, s (e m) ≠ 0 := fun m => (hcs.2 (e m)).1
  have hRs : ∀ m, ∀ z ∈ D.affineChart (Sigma.mk (pa (e m).1) ((e m).2.1, (e m).2.2) : D.ChartIndex), S.coordinateFieldMap TA g Jm hu hinj z ∈ S.chartRing TA g Jm (s (e m)) :=
    fun m z hz => (hcs.2 (e m)).2.2 (hach (e m).1 (e m).2.1 (e m).2.2 z hz)
  have hRm : ∀ m, ∀ z ∈ D.affineChart (Sigma.mk (pa (e m).1) ((e m).2.1, (e m).2.2) : D.ChartIndex),
      S.coordinateFieldMap TA g Jm hu hinj z ∈ (S.awayToFractionField TA g Jm (hsne m)).range := fun m z hz =>
    (S.awayToFractionField_range_eq TA g Jm (hsne m)).ge (hRs m z hz)
  refine ⟨_, fun m => (Sigma.mk (pa (e m).1) ((e m).2.1, (e m).2.2) : D.ChartIndex), fun m => s (e m), hsne, hRm,
    AwayCovers.span_sup_eq_top_reindex e s _ hcs.1, fun m => ?_⟩
  have hfin := JetSetup.ChartMaps.smooth_at_chart S D hSm hG TA g Jm hg hic hu hinj heeT (hδ0 (e m).1) (pa (e m).1)
    (e m).2.1 (e m).2.2 (X' (e m).1) (hXP (e m).1) (hY7 (e m).1 (e m).2.1 (e m).2.2) (w (e m).1) (s (e m)) (hsne m)
    (hXle (e m).1) (le_trans (ChartSubalgebras.le_away _ _) (hcs.2 (e m)).2.2) (hRs m) (hRm m)
    ((β (e m).1 (e m).2.1 : S.FrameChartField TA g Jm) * ν (e m).1 (e m).2.2)
    (Subalgebra.mul_mem _ (β (e m).1 (e m).2.1).2 (ν (e m).1 (e m).2.2).2)
    (htY (e m).1 (e m).2.1 (e m).2.2) (e₁ (e m).1) (e₂ (e m).1) (e₃ (e m).1) (mm (e m).1 + 1)
    (hwx (e m).1).2.2.1 (hcs.2 (e m)).2.1
  beta_reduce
  exact hfin

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
