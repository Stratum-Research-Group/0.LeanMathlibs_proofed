import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosurePow
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ConductorPullbackThroughBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupNearLevel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogBlowupInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsComponentIdealData_of_conductor (m : ℕ) (hRes : ExistsResidueMap.{u} p) (hHF : ExistsHypersurfaceFrame.{u} p) (hHS : ComponentRestrictionSnc.{u} p)
    (hHQ : AdmissibleIdealPullbackToComponent.{u} p) (hCond : ConductorAdmissible.{u} p) (hJN : NormalizedBlowupEqBlowupIntegralClosurePow.{u} p) (hJB : BlowupBoundaryConductorIdealEq.{u} p)
    (hJS : IdealCosupportEqBoundaryCosupport.{u} p) (hJM : IdealMonomialOnSncOpenOfLogBlowup.{u} p) (hJC : IdealMonomialOnSncOpenOfPrincipal.{u} p)
    (gLev : LevelIdealPullbackAlong.{u} p) (gOff : UnionOffBoundaryIsOpen.{u} p) (gLO : LevelOpenPartIsOpen.{u} p)
    (gCond : ConductorPullbackThroughBlowup.{u} p) : ExistsComponentIdealData.{u} p m := by
  intro hS hTS c Vs0 Vs1 V0a Ja h1 O hO
  obtain ⟨-, -, -, hJa, -, -, -, hV0W, hV0P, hN1, -⟩ := h1
  have hW : c.F.IsBlowupModel (normalizedBlowup c.F.X Ja) := ⟨Ja, hJa.1, rfl⟩
  have hdvr := ((c.dd.1 0).2 O hO).2.1
  obtain ⟨KH, fKH, aKH, ρ, hres⟩ := hRes c.K O hdvr
  obtain ⟨hfKH, FH, hfr, okH, ddH, satH⟩ := hHF c.K c.F c.okF c.D c.dd c.sat _ hW O hO KH ρ hres
  let h : ComponentSetting.{u} p c.K :=
    { F := c.F, okF := c.okF, m := m, D := c.D, dd := c.dd, sat := c.sat, Wa := normalizedBlowup c.F.X Ja, model := hW,
      O := O, hO := hO, KH := KH, ρ := ρ, res := hres, FH := FH, hfr := hfr }
  have : TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := hfKH
  have hHQa := hHQ c.K c.F c.okF c.D c.dd c.sat _ hW O hO KH ρ hres FH hfr c.a c.qa
  have hHQb := hHQ c.K c.F c.okF c.D c.dd c.sat _ hW O hO KH ρ hres FH hfr c.b c.qb
  obtain ⟨hVHo, hVHsnc, hVHπ, hVHnear⟩ := hHS c.K c.F c.okF c.D c.dd c.sat _ hW O hO KH ρ hres FH hfr V0a hV0W
    (fun R hR _ => (hV0P R hR).1.1) (fun R hR => (hV0P R hR).1.2)
  have hcast : ∀ n : ℕ, Real.exp (-(((n : ℚ) / c.r : ℚ) : ℝ)) = Real.exp (-((n : ℝ) / c.r)) := fun n => by
    push_cast; rfl
  have hself : FH.IsBlowupModel FH.X := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.baseIsModel p KH 0 FH
  have hDS : IsSncStructureNear FH (traceDivisors c.F c.D O ρ) (sublevelSet FH (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a))
      (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) (Real.exp (-(((c.n₁ : ℚ) / c.r : ℚ) : ℝ))))
      FH.X (componentPart O ρ V0a) := by
    refine ⟨hself, hVHo, hVHsnc, hVHπ, ?_⟩
    rw [hcast]
    exact isTubeNeighborhood_mono (hVHnear _ hN1) (fun w hw => ⟨hw.1, hHQa.2.2 c.a c.b _ c.qa c.qb hw⟩) subset_rfl
  have hprVH : ∀ S ∈ componentPart O ρ V0a, IsPrincipalAt (pullback FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a))) S ∧
      IsPrincipalAt (pullback FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b))) S := by
    intro S hS
    obtain ⟨R, hR, hRO, rfl⟩ := hS
    have hSX : residueSubalgebra O ρ R ∈ FH.X := hVHo.1 ⟨R, hR, hRO, rfl⟩
    exact ⟨(isPrincipalAt_congr (pullback_eq_self_of_mem p hHQa.1.1 hSX)).2
        (hHQa.2.1 R (hV0W.1 hR) hRO (isPrincipalAt_pullback_of_mem_normalizedBlowup p (fun R hR => (c.prX R hR).1) (hV0W.1 hR))),
      (isPrincipalAt_congr (pullback_eq_self_of_mem p hHQb.1.1 hSX)).2
        (hHQb.2.1 R (hV0W.1 hR) hRO (isPrincipalAt_pullback_of_mem_normalizedBlowup p (fun R hR => (c.prX R hR).2.1) (hV0W.1 hR)))⟩
  have hccQ : FH.IsAdmissibleIdeal FH.X (pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) := (hCond c.K h).1
  have hcc1 : ∀ S ∈ FH.X, (∃ T ∈ componentClosure (normalizedBlowup c.F.X Ja) O ρ, Dominates S T ∧ IsRegularLocalRing T) →
      (1 : KH) ∈ pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor S := (hCond c.K h).2
  have hIZ : IdealsCosupportedInBoundary FH (fun _ : Fin 1 => pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) := fun _ =>
    ⟨hccQ.1, fun S hS f hf => hccQ.2.2 S hS (by rw [pullback_eq_self_of_mem p FH.idl hS]; exact hf)⟩
  have hccP : ∀ S ∈ componentPart O ρ V0a, IsPrincipalAt (pullback FH.X (pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor)) S := by
    intro S hS
    obtain ⟨R, hR, hRO, rfl⟩ := hS
    have hSX : residueSubalgebra O ρ R ∈ FH.X := hVHo.1 ⟨R, hR, hRO, rfl⟩
    have hHa : residueSubalgebra O ρ R ∈ componentClosure (normalizedBlowup c.F.X Ja) O ρ := image_mem_of_isOpenSubspace_of_le_component p h hV0W hR hRO
    have hPt : IsChartPoint (residueSubalgebra O ρ R) := by
      obtain ⟨A, hA, hSA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt FH.var hSX
      exact ⟨A, hA, hSA⟩
    have hreg : IsRegularLocalRing (residueSubalgebra O ρ R) := by
      by_cases h1 : (1 : KH) ∈ pullback FH.X FH.π (residueSubalgebra O ρ R)
      · rw [pullback_eq_self_of_mem p FH.idl hSX] at h1
        exact Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.isRegularLocalRingOfSnc p KH _ _ hPt (ddH.2 _ hSX h1).1
      · exact Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.isRegularLocalRingOfSnc p KH _ _ hPt (hVHsnc _ ⟨R, hR, hRO, rfl⟩ h1).1
    exact (isPrincipalAt_congr (pullback_eq_self_of_mem p hccQ.1 hSX)).2 <|
      isPrincipalAt_pullback_conductor_of_one_mem (hcc1 _ hSX ⟨_, hHa, ⟨le_rfl, fun _ h => h⟩, hreg⟩)
  have hr : (0 : ℚ) < c.r := by exact_mod_cast c.hr
  have hqlt : (c.n₁ : ℚ) / c.r < (c.n₂ : ℚ) / c.r := by
    rw [div_lt_div_iff_of_pos_right hr]; exact_mod_cast c.hn.2.1
  have hLevP : ∀ S ∈ componentPart O ρ V0a, IsPrincipalAt (pullback FH.X (levelIdeal FH (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a))
      (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) c.r c.n₂)) S := by
    rintro S ⟨R, hR, hRO, rfl⟩
    exact (gLev c.K h c.a c.b c.qa c.qb c.r c.n₂ R (hV0W.1 hR) hRO (hVHo.1 ⟨R, hR, hRO, rfl⟩)).1 (hV0P R hR).2
  have hNHo := gLO KH FH okH _ _ hHQa.1 hHQb.1 FH.X (componentPart O ρ V0a) hself hVHo c.r c.n₂
  obtain ⟨j0, hM, hMonoK⟩ : ∃ j0 : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH,
      IsLogResolutionIdealPrincipalBoundary FH (traceDivisors c.F c.D O ρ) (fun _ : Fin 1 => pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) j0 ∧
      ∀ MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH, blowup FH.X MM = normalizedBlowup FH.X j0 → (∀ S ∈ FH.X, idealIntegralClosure S (MM S) = MM S) →
        IsCoherentIdeal FH.X MM → IsCosupportedIn FH.X MM FH.π →
        ∀ S ∈ levelOpen FH (componentPart O ρ V0a) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a)) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) c.r c.n₂,
          Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback FH.X FH.π) (traceDivisors c.F c.D O ρ)
            (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) S := by
    by_cases hp0 : ((p : ℕ) : KH) = 0
    · obtain ⟨j0, hM, hpr⟩ := hTS KH FH okH hp0 satH m (traceDivisors c.F c.D O ρ) ddH (componentPart O ρ V0a) hVHo
        (fun S hS h1 => isSncWithDivisors_congr (pullback_eq_self_of_mem p FH.idl (hVHo.1 hS))
          (hVHsnc S hS (by rw [pullback_eq_self_of_mem p FH.idl (hVHo.1 hS)]; exact h1)))
        (fun S hS => (isPrincipalAt_congr (pullback_eq_self_of_mem p FH.idl (hVHo.1 hS))).1 (hVHπ S hS)) 1
        (fun _ => pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) hIZ
        (fun _ S hS => (isPrincipalAt_congr (pullback_eq_self_of_mem p hccQ.1 (hVHo.1 hS))).1 (hccP S hS))
      exact ⟨j0, hM, fun MM hbl hMMc hMMi hMMcos => hJC c.K h j0 MM _ hM.1 hbl hMMc hMMi hMMcos hNHo
        (fun S hS h1 => hVHsnc S hS.1 h1) (fun S hS => hVHπ S hS.1) (fun S hS => hpr S hS.1)⟩
    · obtain ⟨j0, hM, hExt⟩ := hS KH FH okH hp0 (traceDivisors c.F c.D O ρ) ddH satH _ _ hHQa.1 hHQb.1
        ((c.n₁ : ℚ) / c.r) ((c.n₂ : ℚ) / c.r) (by positivity) hqlt FH.X (componentPart O ρ V0a) hDS hprVH 1
        (fun _ => pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) hIZ (fun _ => hccP)
      obtain ⟨VH1, V0, hLog, hV01, hV0n, hNear0⟩ := hExt
      obtain ⟨hV'n, hV'1⟩ := gOff KH FH okH (traceDivisors c.F c.D O ρ) ddH j0 hM.1 (componentPart O ρ V0a) VH1 V0 hVHo hLog
        hV01 hV0n
      have hNear0' : IsTubeNeighborhood FH (V0 ∪ {S | S ∈ VH1 ∧ (1 : KH) ∈ pullback FH.X FH.π S})
          (sublevelSet FH (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a)) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b))
            (Real.exp (-((c.n₂ : ℝ) / c.r)))) := by
        rw [← hcast]; exact isTubeNeighborhood_mono hNear0 subset_rfl Set.subset_union_left
      have hCA : ∀ S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH, (∃ T ∈ levelOpen FH (componentPart O ρ V0a)
          (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a)) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) c.r c.n₂,
            Dominates S T) → (S ∈ normalizedBlowup FH.X j0 ↔ S ∈ VH1) :=
        normalizedBlowupEqLogBlowupNearLevel p c.K h _ _ hHQa.1 hHQb.1 c.r c.n₂ c.hr (componentPart O ρ V0a) VH1
          (V0 ∪ {S | S ∈ VH1 ∧ (1 : KH) ∈ pullback FH.X FH.π S}) j0 hM.1 hVHo hLevP hLog
          (logBlowupOpenInModel p KH FH _ okH ddH FH.X _ _ hself hVHo hLog) hV'n hV'1 hNear0'
          (fun S hS h1 => Or.inr ⟨hS, h1⟩)
      obtain ⟨Jl, hJli, hJlm, hJlc, hVH1⟩ := hLog
      have hEq : ∀ S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH, (∃ T ∈ levelOpen FH (componentPart O ρ V0a)
          (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a)) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) c.r c.n₂,
            Dominates S T) → (S ∈ normalizedBlowup FH.X j0 ↔ S ∈ normalizedBlowup (levelOpen FH (componentPart O ρ V0a)
          (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.a)) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.b)) c.r c.n₂) Jl) := by
        rintro S ⟨T, hT, hST⟩
        rw [hCA S ⟨T, hT, hST⟩, hVH1]
        exact mem_normalizedBlowup_iff_of_subset p FH.var hVHo.1 (by intro x hx; exact hx.1) hT hST
      exact ⟨j0, hM, fun MM hbl hMMc hMMi hMMcos => hJM c.K h j0 MM _ _ hp0 hM.1 hbl hMMc hMMi hMMcos hNHo
        (fun S hS h1 => hVHsnc S hS.1 h1) (fun S hS => hVHπ S hS.1)
        ⟨Jl, isCoherentIdeal_of_subset hJli (fun S hS => hS.1), fun S hS => hJlm S hS.1, fun S hS => hJlc S hS.1, rfl⟩ hEq⟩
  obtain ⟨d, -, hbl⟩ := hJN KH FH.X FH.var okH.2.1 j0 hM.1.1
  obtain ⟨hMMi, hMMc⟩ := integralClosureIdeal p KH FH.X FH.var okH.2.1 j0 hM.1.1 d
  set MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH :=
    fun S => idealIntegralClosure S (spanIn S ((Submodule.span S (j0 S) ^ d : Submodule S KH) : Set KH)) with hMM
  have hMMcos : IsCosupportedIn FH.X MM FH.π :=
    isCosupportedIn_idealIntegralClosure_pow d (fun S hS f hf => hM.1.2.2 S hS (by rw [pullback_eq_self_of_mem p FH.idl hS]; exact hf))
  have hPC : ∀ S ∈ normalizedBlowup FH.X j0, IsPrincipalAt (pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) S := fun S hS => by
    have e : pullback FH.X (pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor) S = pullback (componentClosure (normalizedBlowup c.F.X Ja) O ρ) conductor S :=
      gCond c.K h j0 hM.1 S hS
    exact (isPrincipalAt_congr e).1 ((hM.2 S hS).2.2 0)
  have hBl : blowup (componentClosure (normalizedBlowup c.F.X Ja) O ρ) (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) =
      normalizedBlowup FH.X j0 := hJB c.K h j0 MM hM.1 hMMi hbl (fun S hS => ⟨hPC S hS, (hM.2 S hS).2.1⟩)
  obtain ⟨hcs1, hcs2⟩ : IsCosupportedIn (componentClosure (normalizedBlowup c.F.X Ja) O ρ)
      (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) ∧
      IsCosupportedIn (componentClosure (normalizedBlowup c.F.X Ja) O ρ) (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π))
        (boundaryConductorIdeal FH.X (pullbackAlong (normalizedBlowup c.F.X Ja) O ρ (pullback c.F.X c.F.π)) MM) := hJS c.K h MM hMMi hMMcos
  have hMono := hMonoK MM hbl (fun S hS => hMMc S hS) hMMi hMMcos
  refine ⟨KH, fKH, aKH, ρ, FH, j0, MM, hres, hfr, okH, hM.1, hMMi, fun S hS => (hM.2 S hS).1,
    fun S hS => ⟨hPC S hS, (hM.2 S hS).2.1⟩, hBl, hcs1, hcs2, ?_⟩
  rintro S ⟨R, ⟨hR, hEqR⟩, hRO, rfl⟩
  exact hMono _ ⟨⟨R, hR, hRO, rfl⟩,
    (gLev c.K h c.a c.b c.qa c.qb c.r c.n₂ R (hV0W.1 hR) hRO (hVHo.1 ⟨R, hR, hRO, rfl⟩)).2 hEqR⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
