import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPointRingChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

theorem radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hni : NormalizationInvariant Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (htg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) : RadiusTorsorOverSncDomain Λ p κ red s t φ := by
  intro _hWB K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V hsc hr hRad hPr hDom
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, hsnc, hVinv, -⟩ := hDom
  have hgrad := TorsorChart.grading_piece_eq_of_isTorsorOf hRad
  obtain ⟨hTt, hTK, hX₂, hπ₂, -, hup, -, -⟩ := id hRad
  have hHX := TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  have hHV := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  obtain ⟨heq, hopen⟩ := torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN F F₂ V J r₀ T hJ hVo hVinv hPr hr hRad
  have hptX := TorsorChart.exists_torsorChart_genOn_of_mem_torsor hb hgr hk hnf hI F hJ hHX hTt hTK
  have hW₁var := (hN.var F.var hJ.1).1
  have genπ : ∀ (A : Subalgebra Λ K) n₁ n₂, IsRadiusTorsorChartData F.G F.X F.π unitIdeal A n₁ n₂ →
      ∀ R₂ ∈ spec (radiusTorsorChart A n₁ n₂ r₀ T), F₂.π R₂ = spanIn R₂ {algebraMap K K₂ n₁} := by
    intro A n₁ n₂ hD R₂ hR₂
    have hG : IsGeneratedOn A (pullback F.X F.π) {n₁} := ⟨Set.singleton_subset_iff.2 hD.2.2.2.1, fun R hR => by
      rw [hI.pull_self F.var F.idl (hD.2.2.1 hR)]; exact (hD.2.2.2.2.2.2.2 R hR).1⟩
    have hR₂X : R₂ ∈ F₂.X := by rw [hX₂]; exact ⟨A, n₁, n₂, hD, hR₂⟩
    rw [hπ₂ R₂ hR₂X, (TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hG).2 R₂ hR₂, Set.image_singleton]
  have hQ : F₂.IsAdmissibleIdeal F₂.X (pullToExtension F.X J) := by
    refine ⟨hI.loc (fun R' hR' => ?_), hI.inv_loc (fun R' hR' => ?_), fun R' hR' => ?_⟩
    · rw [hX₂] at hR'
      obtain ⟨A, n₁, n₂, S, hD, hR's, -, hSg, -, hS0, s, hs⟩ := hptX R' hR'
      exact ⟨_, _, (TorsorChart.isChart_torsorChart hb hnf hHX hTK hD).1, hR's, TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hSg,
        _, ⟨s, hs, rfl⟩, (map_ne_zero _).2 (hS0 s hs)⟩
    · rw [hX₂] at hR'
      obtain ⟨A, n₁, n₂, S, hD, hR's, -, hSg, hSh, -, -⟩ := hptX R' hR'
      obtain ⟨hC, h₁, h₂, hq⟩ := TorsorChart.isChart_torsorChart hb hnf hHX hTK hD
      refine ⟨_, _, hC, RadiusTorsorChart.radiusTorsorChart_isHomogeneous hgr hni hD h₁ h₂ hr hq hTK hgrad, hR's,
        TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hSg, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨l, hl⟩ := hSh s hs
      exact ⟨_, hup l s hl⟩
    · have hR'X := hR'
      rw [hX₂] at hR'
      obtain ⟨A, n₁, n₂, S, hD, hR's, -, hSg, -, -, -⟩ := hptX R' hR'
      rw [hI.pull_self F₂.var F₂.idl hR'X, genπ A n₁ n₂ hD R' hR's,
        (TorsorChart.genOn_torsorChart_pullToExtension hb hv hk hHX hTt hTK hD hSg).2 R' hR's]
      have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD hR's
      have hn : n₁ ∈ pullback F.X F.π (comapBase (K := K) R') := by
        rw [hI.pull_self F.var F.idl (hD.2.2.1 hRA), (hD.2.2.2.2.2.2.2 _ hRA).1]
        exact Submodule.subset_span rfl
      obtain ⟨-, N, hN'⟩ := hJ.2.2 _ (hD.2.2.1 hRA) hn
      rw [hSg.2 _ hRA, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le le_rfl] at hN'
      refine TorsorChart.spanIn_singleton_subset_rad_of_pow_mem (RadiusTorsor.le_of_mem_spec hR's
        (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A n₁ n₂ r₀ T ⟨n₁, hD.2.2.2.1, rfl⟩)) N ?_
      rw [← map_pow, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le le_rfl]
      exact TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase (R₀ := comapBase (K := K) R') (R' := R') (S := S) le_rfl hN'
  refine ⟨⟨_, ⟨_, hQ, rfl⟩, hopen⟩, ?_, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hVne
    obtain ⟨A, m₁, m₂, hD, -⟩ :=
      RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV R hR
    exact ⟨⊤, A, m₁, m₂, hD, hb.top (TorsorChart.isChart_torsorChart hb hnf hHV hTK hD).1.2.1⟩
  · rintro R' ⟨A, m₁, m₂, hD, hR'⟩
    obtain ⟨hC, h₁, h₂, hq⟩ := TorsorChart.isChart_torsorChart hb hnf hHV hTK hD
    exact ⟨_, hC, RadiusTorsorChart.radiusTorsorChart_isHomogeneous hgr hni hD h₁ h₂ hr hq hTK hgrad, hR', fun R'' h => ⟨A, m₁, m₂, hD, h⟩⟩
  · intro R' hR'T
    have hR'n : R' ∈ normalizedBlowup F₂.X (pullToExtension F.X J) := by
      have h := hR'T; rw [heq] at h; exact h.1
    obtain ⟨A, m₁, m₂, hD, hR'⟩ := id hR'T
    obtain ⟨-, h₁, h₂, -⟩ := TorsorChart.isChart_torsorChart hb hnf hHV hTK hD
    have hRA := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHV hTt hTK hD hR'
    have hRV : comapBase (K := K) R' ∈ V := hD.2.2.1 hRA
    have hlocR : IsLocalSubalgebra (comapBase (K := K) R') := (hb.spec_iff.1 hRA).1
    have hloc' : IsLocalSubalgebra R' := (hb.spec_iff.1 hR').1
    obtain ⟨hgm₁, hgm₂⟩ := hD.2.2.2.2.2.2.2 _ hRA
    have hle : radiusTorsorChart A m₁ m₂ r₀ T ≤ R' := RadiusTorsor.le_of_mem_spec hR'
    have hAR : ∀ a ∈ A, algebraMap K K₂ a ∈ R' :=
      fun a ha => hle (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r₀ T ⟨a, ha, rfl⟩)
    have e1 : pullToExtension V (pullback F.X F.π) R' = spanIn R' {algebraMap K K₂ m₁} := by
      rw [ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRV (RadiusTorsor.dominates_refl _) (fun R₃ hR₃ hd₃ => hv.dom_eq hW₁var (hVo.1 hR₃)
        (hVo.1 hRV) hlocR hd₃ (RadiusTorsor.dominates_refl _)) hgm₁, Set.image_singleton]
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd₂⟩ := id hR'n
    have hR₂' := hR₂
    rw [hX₂] at hR₂'
    obtain ⟨A₀, n₁, n₂, -, hD₀, hR₂s, -⟩ := hptX R₂ hR₂'
    have e2 : frameBoundaryIdeal F₂ R' = spanIn R' {algebraMap K K₂ n₁} := by
      show pullback F₂.X F₂.π R' = _
      rw [hI.pull_at F₂.var hR₂ hloc' hd₂, genπ A₀ n₁ n₂ hD₀ R₂ hR₂s, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd₂.1]
    have hR₀A := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD₀ hR₂s
    have hdR := TorsorChart.dominates_comapBase (K := K) hd₂
    have e3 : spanIn (comapBase (K := K) R') {m₁} = spanIn (comapBase (K := K) R') {n₁} := by
      rw [← hgm₁]
      show pullback F.X F.π _ = _
      rw [hI.pull_at F.var (hD₀.2.2.1 hR₀A) hlocR hdR, (hD₀.2.2.2.2.2.2.2 _ hR₀A).1, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hdR.1]
    obtain ⟨-, g₁, -, -⟩ := TorsorChart.isChart_torsorChart hb hnf hHX hTK hD₀
    obtain ⟨r1, r2⟩ := LaurentAdjoin.div_mem_and_div_mem_of_spanIn_eq h₁ g₁ e3
    have e4 : spanIn R' {algebraMap K K₂ n₁} = spanIn R' {algebraMap K K₂ m₁} :=
      TorsorChart.spanIn_singleton_eq_of_div_mem ((map_ne_zero _).2 g₁) ((map_ne_zero _).2 h₁)
        (by rw [← map_div₀]; exact r2) (by rw [← map_div₀]; exact r1)
    have hm₂U : IsUnitIn (comapBase (K := K) R') m₂ :=
      RadiusTorsor.isUnitIn_of_one_mem_spanIn (hAR m₂ hD.2.2.2.2.1) (by rw [← hgm₂]; exact (comapBase (K := K) R').one_mem)
    have hu := TorsorChart.isUnitIn_torsorUnit h₁ h₂ hTt hR'
    have hv' : IsUnitIn R' (radiusTorsorUnit m₁ m₂ r₀ T * algebraMap K K₂ m₂⁻¹) :=
      TorsorChart.isUnitIn_mul hu (RadiusTorsor.isUnitIn_comapBase_iff.1 (TorsorChart.isUnitIn_inv hm₂U))
    have hTr : T ^ r₀ = algebraMap K K₂ m₁ * (radiusTorsorUnit m₁ m₂ r₀ T * algebraMap K K₂ m₂⁻¹) := by
      have g1 : algebraMap K K₂ m₁ ≠ 0 := (map_ne_zero _).2 h₁
      have g2 : algebraMap K K₂ m₂ ≠ 0 := (map_ne_zero _).2 h₂
      unfold radiusTorsorUnit; rw [map_div₀, map_inv₀]; field_simp
    have hTR : T ^ r₀ ∈ R' := by rw [hTr]; exact R'.mul_mem (hAR m₁ hD.2.2.2.1) hv'.1
    have hnorm := (RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk) hHV hTt hTK R' hR'T).2.1
    have hTmem : T ∈ R' := by
      refine hnorm T (IsIntegral.of_pow hr ?_)
      exact (isIntegral_algebraMap : IsIntegral R' (algebraMap R' K₂ ⟨T ^ r₀, hTR⟩))
    have eπ : frameBoundaryIdeal F₂ R' = spanIn R' {T ^ r₀} := by
      rw [e2, e4, hTr, TorsorChart.spanIn_mul_isUnitIn ((map_ne_zero _).2 h₁) hv']
    refine ⟨?_, hTmem, eπ⟩
    have hgV : ∀ R ∈ V, IsLogRegular (pullback F.X F.π) R ∧ IsPrincipalAt (pullback F.X F.π) R :=
      fun R hR => ⟨⟨(hsnc R hR).1.choose⟩, (hsnc R hR).2⟩
    have hg := htg K j F hsc (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV K₂ T hTt hTK hgV R' hR'T
    show Nonempty (LogCoordinates R' (frameBoundaryIdeal F₂ R'))
    rw [e2, e4, ← e1]; exact hg

theorem exists_extension_of_isRadiusTorsorFrame {Λ : Type u} [CommRing Λ] (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (K K' : Type u) [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ)
    (F : EquivariantBoundaryVariety Λ K j) (V' : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1))
    (hr : 0 < r) (hInv : F.G.IsCoveredByHomogeneousCharts V') (hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F V' Nn Dd) (hTor : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F V' Nn Dd r T F')
    (w : LocalSeminorm Λ K) (hwV : w.R ∈ V') (h1 : (1 : K) ∈ Nn w.R) (c : ℝ) (hc : 0 < c) :
    ∃ w' : LocalSeminorm Λ K', w'.R ∈ F'.X ∧ w'.RestrictsTo w ∧ w'.v T ^ r = c := by
  obtain ⟨hTr, hTK, hX, -⟩ := hTor
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hwA, h12, h21⟩ := exists_isRadiusTorsorChartData_of_one_mem hb hgr hInv hTH hwV h1
  have hloc : IsLocalSubalgebra w.R := (hb.spec_iff.1 hwA).1
  haveI : IsLocalRing w.R := hb.loc_iff.1 hloc
  obtain ⟨-, -, -, -, hFr, hIC, -⟩ := hb.pt ⟨A, hRadiusTorsorChartData.1, hwA⟩
  haveI := hFr
  haveI := hIC
  have hρ : 0 < c ^ ((r : ℝ)⁻¹) := Real.rpow_pos_of_pos hc _
  have hAw : A ≤ w.R := le_of_mem_spec hwA
  obtain ⟨hm₁, hm₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hTH.2.2.2.2.2 hTH.2.2.2.2.1 hRadiusTorsorChartData hwA
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm.gaussPoint w T hTr hρ, ?_, gaussPoint_restrictsTo, ?_⟩
  · rw [hX]
    refine ⟨A, m₁, m₂, hRadiusTorsorChartData, ?_⟩
    have hTA' : T ∈ radiusTorsorChart A m₁ m₂ r T := by
      rw [← normalization_laurentAdjoinWithVariable hm₁ hm₂ hr h12]
      exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
    have hAA' : ∀ a ∈ A, algebraMap K K' a ∈ radiusTorsorChart A m₁ m₂ r T :=
      fun a ha => mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩
    exact hb.spec_iff.2 ⟨isLocalSubalgebra_point _, radiusTorsorChart_le_gaussPointRing (hT := hTr) (hρ := hρ) hTK hAw (hAw h12) (hAw h21) r,
      exists_eq_div_of_mem_gaussPointRing (hT := hTr) (hρ := hρ) (hb.spec_iff.1 hwA).2.2 hAA' hTA'⟩
  · rw [gaussPoint_apply_T]; exact Real.rpow_inv_natCast_pow hc.le hr.ne'

theorem existsLiftToRadiusTorsor_of_radiusTorsorIsLogRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hni : NormalizationInvariant Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hp : ValuativePointProperties Λ) (htg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) :
    ExistsLiftToRadiusTorsor Λ p κ red s t φ := by
  intro hWB K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V hsc hr hRad hPr hDom w hw
  obtain ⟨⟨hwX, hw1, R, hRV, hwc⟩, -, hwn⟩ := hw
  have hDom' := hDom
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom
  obtain ⟨⟨W₂, hW₂, hVW₂⟩, -, -, hpt⟩ :=
    radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular Λ p κ red s t φ hb hgr hv hm hk hnf hni hI hN htg hWB K K₂ j F F₂ T r₀ V hsc hr hRad hPr hDom'
  obtain ⟨hTt, hTK, hX₂, -, -, -, -, -⟩ := id hRad
  have hHX := TorsorChart.torsorHypotheses_space hv hm hI F hr hPr
  have hHV := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  obtain ⟨hW₁var, hW₁mod, -, -⟩ := hN.var F.var hJ.1
  have hWmod : F.IsBlowupModel (normalizedBlowup F.X J) := hm.isModel_blowup (hm.self F).1 hJ
  obtain ⟨A, m₁, m₂, hD, hRA⟩ :=
    RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hHV R hRV
  obtain ⟨-, h₁, h₂, -⟩ := TorsorChart.isChart_torsorChart hb hnf hHV hTK hD
  obtain ⟨hgm₁, hgm₂⟩ := hD.2.2.2.2.2.2.2 R hRA
  have hRW : R ∈ normalizedBlowup F.X J := hVo.1 hRV
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hvm₁ : w.v m₁ = Real.exp (-1) := by
    rw [← hwn, ← hp.norm_pull F.var hW₁var hW₁mod.1 F.idl ⟨R, hRW, hwc⟩]
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hp.norm hW₁var hRW hwc (Set.finite_singleton m₁) (Set.singleton_nonempty m₁)
      (Set.singleton_subset_iff.2 (hAR hD.2.2.2.1)) hgm₁
    rw [Set.mem_singleton_iff.1 hg] at hge; exact hge.symm
  have hm₂R : IsUnitIn R m₂ := RadiusTorsor.isUnitIn_of_one_mem_spanIn (hAR hD.2.2.2.2.1) (by rw [← hgm₂]; exact R.one_mem)
  obtain ⟨hwW, hw1'⟩ := ((hm.var hWmod).2.2.2.2.2 w.R).2 ⟨hwX, hw1⟩
  have hpIdl := (hI.pull_idl F.var (TorsorChart.isOpenSubspace_self hv hW₁var) hW₁mod.1 F.idl).1
  have hm₁w : IsUnitIn w.R m₁ := by
    refine RadiusTorsor.isUnitIn_of_one_mem_spanIn (hwc.1 (hAR hD.2.2.2.1)) ?_
    rw [← ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hwc.1, ← hgm₁, ← hI.gen hW₁var hpIdl hRW hwW hwc.1]; exact hw1'
  have hm₂w : IsUnitIn w.R m₂ := LaurentAdjoin.isUnitIn_of_le hwc.1 hm₂R
  obtain ⟨w₂, hw₂X, hres, hvT⟩ := exists_extension_of_isRadiusTorsorFrame hb hgr K K₂ j F F.X F.π unitIdeal r₀ T F₂ hr F.inv
    hHX.2.2.2.2.2 hRad w hwX hw1 (Real.exp (-1)) (Real.exp_pos _)
  have hw₂X' := hw₂X
  rw [hX₂] at hw₂X'
  obtain ⟨A₀, n₁, n₂, -, hD₀, hw₂s, -⟩ := TorsorChart.exists_torsorChart_genOn_of_mem_torsor hb hgr hk hnf hI F hJ hHX hTt hTK _ hw₂X'
  obtain ⟨-, g₁, g₂, -⟩ := TorsorChart.isChart_torsorChart hb hnf hHX hTK hD₀
  have hdw : comapBase (K := K) w₂.R = w.R := hres.1.symm
  have hw₂A₀ := TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hHX hTt hTK hD₀ hw₂s
  obtain ⟨hgn₁, hgn₂⟩ := hD₀.2.2.2.2.2.2.2 _ hw₂A₀
  rw [hdw] at hw₂A₀ hgn₁ hgn₂
  have hnorm := (RadiusTorsor.isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk) hHX hTt hTK w₂.R hw₂X').2.1
  have hA₀w : ∀ a ∈ A₀, a ∈ w.R := fun a ha => RadiusTorsor.le_of_mem_spec hw₂A₀ ha
  have hn₁w : IsUnitIn w.R n₁ := RadiusTorsor.isUnitIn_of_one_mem_spanIn (hA₀w n₁ hD₀.2.2.2.1) (by rw [← hgn₁]; exact hw1)
  have hn₂w : IsUnitIn w.R n₂ :=
    RadiusTorsor.isUnitIn_of_one_mem_spanIn (hA₀w n₂ hD₀.2.2.2.2.1) (by rw [← hgn₂]; exact w.R.one_mem)
  have up : ∀ {x : K}, IsUnitIn w.R x → IsUnitIn w₂.R (algebraMap K K₂ x) := fun h => RadiusTorsor.isUnitIn_comapBase_iff.1 (hdw ▸ h)
  have hu₀ := TorsorChart.isUnitIn_torsorUnit g₁ g₂ hTt hw₂s
  have hTr₀ : T ^ r₀ = algebraMap K K₂ n₁ * (radiusTorsorUnit n₁ n₂ r₀ T * algebraMap K K₂ n₂⁻¹) := by
    have e1 : algebraMap K K₂ n₁ ≠ 0 := (map_ne_zero _).2 g₁
    have e2 : algebraMap K K₂ n₂ ≠ 0 := (map_ne_zero _).2 g₂
    unfold radiusTorsorUnit; rw [map_div₀, map_inv₀]; field_simp
  have hTUnit : IsUnitIn w₂.R T := TorsorChart.isUnitIn_of_pow hnorm hr (by
    rw [hTr₀]; exact TorsorChart.isUnitIn_mul (up hn₁w) (TorsorChart.isUnitIn_mul hu₀ (up (TorsorChart.isUnitIn_inv hn₂w))))
  have hm21 : IsUnitIn w.R (m₂ / m₁) := by rw [div_eq_mul_inv]; exact TorsorChart.isUnitIn_mul hm₂w (TorsorChart.isUnitIn_inv hm₁w)
  have huU : IsUnitIn w₂.R (radiusTorsorUnit m₁ m₂ r₀ T) := by
    unfold radiusTorsorUnit; exact TorsorChart.isUnitIn_mul (up hm21) ⟨w₂.R.pow_mem hTUnit.1 _, pow_ne_zero _ hTUnit.2.1,
      by rw [← inv_pow]; exact w₂.R.pow_mem hTUnit.2.2 _⟩
  have hvu : w₂.v (radiusTorsorUnit m₁ m₂ r₀ T) = 1 := by
    unfold radiusTorsorUnit
    rw [w₂.mul _ (up hm21).1 _ (w₂.R.pow_mem hTUnit.1 _), RadiusTorsor.toFun_pow w₂ hTUnit.1, hvT, ← hres.2,
      div_eq_mul_inv, w.mul _ hm₂w.1 _ hm₁w.2.2, TorsorChart.toFun_inv_of_isUnitIn w hm₁w, hvm₁,
      TorsorChart.toFun_eq_one_of_isCentredAt_of_isUnitIn hwc hm₂R]
    field_simp
  have hAw₂ : A ≤ comapBase (K := K) w₂.R := by rw [hdw]; exact hAR.trans hwc.1
  have hCle : radiusTorsorChart A m₁ m₂ r₀ T ≤ w₂.R := RadiusTorsorChart.radiusTorsorChart_le_of_isIntegrallyClosed hnorm hAw₂ huU.1 huU.2.2
  have hgen : Algebra.adjoin Λ (((mapToExtensionField (K' := K₂) A : Subalgebra Λ K₂) : Set K₂) ∪
      {algebraMap K K₂ (m₂ / m₁) * T ^ r₀, (algebraMap K K₂ (m₂ / m₁) * T ^ r₀)⁻¹}) ≤ RadiusTorsor.valuationSubalgebra w₂ := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨hAw₂ ha, ?_⟩
      show w₂.v (algebraMap K K₂ a) ≤ 1
      rw [← hres.2]; exact (hwc.2 a (hAR ha)).1
    · rintro x hx
      rcases hx with rfl | hx
      · exact ⟨huU.1, hvu.le⟩
      · rw [Set.mem_singleton_iff.1 hx]
        refine ⟨huU.2.2, ?_⟩
        show w₂.v (radiusTorsorUnit m₁ m₂ r₀ T)⁻¹ ≤ 1
        rw [TorsorChart.toFun_inv_of_isUnitIn w₂ huU, hvu, inv_one]
  have hCow := RadiusTorsor.normalization_le_valuationSubalgebra w₂ (hgen.trans (fun x hx => hx.1)) (fun c hc => (hgen hc).2) hnorm
  obtain ⟨R', hR's, hcen⟩ := hp.cen_ex hCle (fun f hf => (hCow hf).2)
  have hR'T : R' ∈ radiusTorsor F V r₀ T := ⟨A, m₁, m₂, hD, hR's⟩
  have hw₂1 : (1 : K₂) ∈ F₂.π w₂.R := by
    obtain ⟨-, -, -, hπ₂, -⟩ := id hRad
    rw [hπ₂ _ hw₂X]
    refine Submodule.subset_span ⟨1, ⟨w.R, hwX, ?_, ?_⟩, map_one _⟩
    · rw [hdw]; exact RadiusTorsor.dominates_refl _
    · rw [hI.pull_self F.var F.idl hwX]; exact hw1
  obtain ⟨hW₂var, -, hW₂mod, -, hW₂tube, -⟩ := hm.var hW₂
  have hR'W₂ : R' ∈ W₂ := hVW₂.1 hR'T
  have htube : w₂ ∈ F₂.tube F₂.X := by
    rw [← hW₂tube]; exact ⟨hw₂X, hw₂1, R', hR'W₂, hcen⟩
  refine ⟨w₂, ⟨⟨hw₂X, hw₂1, R', hR'T, hcen⟩, htube, ?_⟩, hres⟩
  rw [← hp.norm_pull F₂.var hW₂var hW₂mod.1 F₂.idl ⟨R', hR'W₂, hcen⟩]
  obtain ⟨-, hTR', hπR'⟩ := hpt R' hR'T
  obtain ⟨⟨g, hg, hge⟩, -⟩ := hp.norm hW₂var hR'W₂ hcen (Set.finite_singleton (T ^ r₀))
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (R'.pow_mem hTR' _)) hπR'
  rw [hge, Set.mem_singleton_iff.1 hg, RadiusTorsor.toFun_pow w₂ hTUnit.1, hvT]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
