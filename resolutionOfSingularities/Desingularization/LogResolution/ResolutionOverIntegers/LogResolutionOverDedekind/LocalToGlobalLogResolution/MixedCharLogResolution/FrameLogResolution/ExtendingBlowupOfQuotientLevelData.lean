import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncNearComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenterOnComponent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhoodMonotone

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isTubeNeighborhood_mono {j : ℕ} (F : EquivariantBoundaryVariety k K j) {V : PointSpace k K} {C C' : Set (LocalSeminorm k K)} (h : IsTubeNeighborhood F V C)
    (hs : C' ⊆ C) : IsTubeNeighborhood F V C' := by
  obtain ⟨hL, O, hO, hCO, hOL⟩ := h
  exact ⟨hs.trans hL, O, hO, hs.trans hCO, hOL⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhoodMonotone

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhoodMonotone

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsExtendingBlowupOfQuotientLevelData (hdrop : SncDivisorTailOfPrincipal.{u} p) (hK3 : SncOfSncForSubdivisorLogBlowup.{u} p) (hK6 : LogBlowupCompOnSnc.{u} p) (hExt : ExtendsOfLogBlowupOpens.{u} p) :
    ∀ m, ExistsExtendingBlowupOfQuotientLevelData.{u} p m := by
  intro m hSR c Vs0 Vs1 V0a Ja h1 Wb Vb h3 a' b' W'' V'' s h4
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  obtain ⟨hVs0log, ⟨W0, hW0, hVs0W0⟩, hVs0snc, hJa, -, hVs1log, hV0aVs1, hV0aWa, hV0asnc, -, hNearN⟩ := h1
  obtain ⟨hWb, hWbdom, hVbWb, hNlog, -, -, -, -⟩ := h3
  obtain ⟨ha', hb', hs, hstr'', hpr'', hV''log, hlev, hD1⟩ := h4
  have hTail := divisorTailProperties_of_sncDivisorTailOfPrincipal p hdrop c.K c.F c.D c.okF c.dd
  have hIpr : ∀ i, ∀ R ∈ V'', IsPrincipalAt (pullback c.F.X (c.I i)) R := by
    intro i R hR
    obtain ⟨hW''v, -, hW''mod, -, -, -⟩ := hM.var (K := c.K) hstr''.1
    have hRW : R ∈ W'' := hstr''.2.1.1 hR
    obtain ⟨R0, hR0, hd⟩ := hW''mod.1 R hRW
    have hloc : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_of_isNormalVariety hB hW''v hRW
    obtain ⟨g, hg⟩ := (c.prX R0 hR0).2.2.2 i
    refine ⟨g, ?_⟩
    rw [hI.pull_at c.F.var hR0 hloc hd, hg, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface.spanIn_spanIn_of_le hd.1]
  obtain ⟨J, hJm, V1, V0, hV1log, hV0V1, hV0W, hV0near⟩ :=
    hSR c.K c.F c.okF (fun i => c.D i.succ) hTail.1 (hTail.2.1 c.sat) a' b' ha' hb' 0 s le_rfl hs W'' V''
      (hTail.2.2.2 _ _ _ hstr'') hpr'' c.l c.I c.hI hIpr
  have hWJ : c.F.IsBlowupModel (normalizedBlowup c.F.X J) := hM.isModel_blowup (hM.self c.F).1 hJm.1
  have hWa : c.F.IsBlowupModel (normalizedBlowup c.F.X Ja) := hM.isModel_blowup (hM.self c.F).1 hJa.1
  refine ⟨J, ⟨hJm.1, fun R hR => ⟨fun hR1 => ?_, (hJm.2 R hR).2⟩⟩, ?_⟩
  · exact sncOfLogBlowupNearComponents p (exists_point_centered_on_component p) hK3 c.K c.F c.okF c.D c.dd c.sat (normalizedBlowup c.F.X J) V0 V1 V''
      (sublevelSet c.F a' b' (Real.exp (-(s : ℝ)))) hWJ (fun R hR h => (hJm.2 R hR).1 h) hstr''.2.2.1
      hstr''.2.2.2.1 ⟨W'', hstr''.1, hstr''.2.1⟩ hV1log hV0W hV0V1 hV0near hD1 R hR hR1
  · have hNWa := isOpenSubspace_trans (isOpenSubspace_levelOpen p c.F c.qa c.qb hWa hV0aWa c.r c.n₂) hV0aWa
    have hNVs1 := isOpenSubspace_trans (isOpenSubspace_levelOpen p c.F c.qa c.qb hWa hV0aWa c.r c.n₂) hV0aVs1
    have hNsnc : ∀ R ∈ levelOpen c.F V0a c.a c.b c.r c.n₂, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R :=
      fun R hR => (hV0asnc R hR.1).1
    obtain ⟨Vs', V₀', hlog', hV₀'Vs', hV₀'W, hnear'⟩ :=
      hExt c.K c.F c.okF c.D c.dd (normalizedBlowup c.F.X J) V0 V1 V'' (normalizedBlowup c.F.X Ja) Wb Vb
        (levelOpen c.F V0a c.a c.b c.r c.n₂) Vs0 Vs1 (sublevelSet c.F a' b' (Real.exp (-(s : ℝ))))
        (sublevelSet c.F c.a c.b (NormalizedBlowupProperties.level c.r c.n₃)) hWJ hWa hWb hWbdom hVbWb hNWa hNsnc
        (fun R hR => (hVs0snc R hR).1) ⟨W0, hW0, hVs0W0⟩ hVs1log hNVs1 hNlog hV''log hV1log hV0W hV0V1
        hV0near hNearN
    have hVssnc : ∀ R ∈ c.Vs, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R := by
      intro R hR
      by_cases h : (1 : c.K) ∈ pullback c.F.X c.F.π R
      · exact isSncWithDivisors_of_off_boundary p c.K c.F c.D c.okF c.dd c.Ws c.str.1 R (c.str.2.1.1 hR) h
      · exact ⟨c.str.2.2.1 R hR h, c.str.2.2.2.1 R hR⟩
    have hlogVs := hK6 c.K c.F c.D c.okF c.dd c.Ws c.Vs c.str.1 c.str.2.1 hVssnc Vs0 Vs' hVs0log hlog'
    refine ⟨Vs', V₀', hlogVs, hV₀'Vs', hV₀'W, isTubeNeighborhood_mono c.F hnear' ?_⟩
    intro w hw
    refine ⟨hlev hw, hw.1, le_trans hw.2 (mul_le_mul_of_nonneg_right ?_ (EmptyNormSphere.idealNorm_nonneg _ _ _))⟩
    unfold NormalizedBlowupProperties.level
    apply Real.exp_le_exp.2
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast c.hn.2.2.2.le

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
