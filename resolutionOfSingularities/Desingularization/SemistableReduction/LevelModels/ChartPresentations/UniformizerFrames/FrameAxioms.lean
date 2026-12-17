import Desingularization.SemistableReduction.LocalDominatingModels.LocalizationProperties
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.DominationAndCenters
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
namespace Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsStableUnderIdealOps
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

structure FrameTheories (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop where
  base : BirationalAlgebra.SubalgebraSpectrumProperties k
  var : BirationalAlgebra.NormalVarietyProperties k
  idls : BirationalAlgebra.CoherentIdealProperties k
  icl : BirationalAlgebra.IntegralClosureProperties k
  normalizedBlowupChartDescription : BirationalAlgebra.NormalizedBlowupChartDescription k
  nbl2 : BirationalAlgebra.NormalizedBlowupProperties k
  closeGen : BirationalAlgebra.ClosureExtensionProperties k
  valuation_point : BirationalAlgebra.SeminormPointProperties k
  model : BirationalAlgebra.NormalizedBlowupModelProperties k

structure FamilyTheories (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop where
  chainProperties : ChainFamilyStability.ChainFamilyProperties k
  stability : ChainFamilyStability.StabilityProperties k
  extUp : ChainFamilyStability.StrictlyStableIdealExtends k

theorem localizedFrameCompatibility_of_frameTheories (L : FrameTheories k) (FC : FamilyTheories k) : LocalizedFrameCompatibility k := by
  intro A J F' c' h
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hJCoherent : Desingularization.LogRegularModels.IsCoherentIdeal A.space J := h.st.1.1
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space J) := (L.normalizedBlowupChartDescription.var hXv hJCoherent).1
  have hNX : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space J) A.space := (L.normalizedBlowupChartDescription.var hXv hJCoherent).2.1.1
  have hVv : Desingularization.LogRegularModels.IsNormalVariety F'.X := F'.var
  have hVN : F'.X ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space J := h.op.1
  have hMod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space J) := ⟨J, h.st.1, rfl⟩
  have hmv := L.model.var hMod
  have hOver : BirationalAlgebra.LiesOver F'.X A.space := by
    intro R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h.op.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hinvV : A.F.G.IsCoveredByInvariantCharts F'.X := h.G_eq ▸ F'.inv
  have hEqv : ChainFamilyStability.IsEquivariant A.c F'.X := fun R hR =>
    (FC.chainProperties.isEquivariant_and_blowup_of_isStable A.c (V := A.space) hXv A.F.inv ⟨h.st.1.1, h.st.1.2.1, h.st.2⟩).2 R (hVN hR)
  have htube : F'.tube F'.X = A.F.tube F'.X := by
    ext w
    constructor
    · rintro ⟨hwR, h1, R, hR, hcR⟩
      rw [h.π_eq _ hwR] at h1
      have := (hmv.2.2.2.2.2 w.R).1 ⟨hVN hwR, h1⟩
      exact ⟨this.1, this.2, R, hR, hcR⟩
    · rintro ⟨hwR, h1, R, hR, hcR⟩
      have h2 := (hmv.2.2.2.2.2 w.R).2 ⟨hwR, h1⟩
      have hsp : w.R ∈ Desingularization.LogRegularModels.spec R := (L.var.gen hNv (hVN hR)).2 ⟨h2.1, hcR.1⟩
      obtain ⟨B, -, hRB, hBV⟩ := h.op.2 R hR
      have hwV : w.R ∈ F'.X := hBV (L.base.trans hRB hsp)
      refine ⟨hwV, ?_, R, hR, hcR⟩
      rw [h.π_eq _ hwV]
      exact h2.2
  have hcen : ∀ w ∈ F'.tube F'.X, ∃ R ∈ F'.X, w.HasCenter R := fun w hw => hw.2.2
  have htube2 : F'.tube F'.X ⊆ A.F.tube A.space := by
    intro w hw
    have hw' := hw
    rw [htube] at hw'
    obtain ⟨hwR, h1, R, hR, hcR⟩ := hw'
    obtain ⟨R₀, hR₀, hd⟩ := hOver R hR
    exact ⟨hwR, h1, R₀, hR₀, LocalizedFrameCompatibility.hasCenter_of_dominates hcR hd⟩
  have hnm : ∀ I, Desingularization.LogRegularModels.IsCoherentIdeal A.space I → ∀ w ∈ F'.tube F'.X, Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w = Desingularization.LogRegularModels.idealNorm A.space I w := by
    intro I hI w hw
    obtain ⟨R, hR, hcR⟩ := hcen w hw
    rw [L.valuation_point.norm_res hNv hVN ⟨R, hR, hcR⟩, L.valuation_point.norm_pull hXv hNv hNX hI ⟨R, hVN hR, hcR⟩]
  have hπn : ∀ w ∈ F'.tube F'.X, Desingularization.LogRegularModels.idealNorm F'.X F'.π w = Desingularization.LogRegularModels.idealNorm A.F.X A.F.π w := by
    intro w hw
    rw [LocalizedFrameCompatibility.idealNorm_congr h.π_eq w]
    exact hnm _ A.F.idl w hw
  have hpull : ∀ R, BirationalAlgebra.IsLocalSubalgebra R → (∃ z ∈ F'.X, Desingularization.LogRegularModels.Dominates R z) →
      Desingularization.LogRegularModels.pullback F'.X F'.π R = A.piIdeal R ∧ ∀ I, Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback A.space I) R = Desingularization.LogRegularModels.pullback A.space I R := by
    intro R hR hz
    refine ⟨?_, fun I => L.idls.pull_pull hXv hVv hOver hR hz⟩
    rw [FrameTransport.pullback_congr h.π_eq]
    exact L.idls.pull_pull hXv hVv hOver hR hz
  have hpullV : ∀ R ∈ F'.X, Desingularization.LogRegularModels.pullback F'.X F'.π R = A.piIdeal R := fun R hR =>
    (hpull R (FrameTransport.isLocalSubalgebra_of_mem L.base hVv hR) ⟨R, hR, le_rfl, subset_rfl⟩).1
  have hL : F'.link = A.F.link ∩ F'.tube F'.X := by
    ext w
    constructor
    · rintro ⟨hw, he⟩
      refine ⟨⟨htube2 hw, ?_⟩, hw⟩
      rw [← hπn w hw]; exact he
    · rintro ⟨⟨-, he⟩, hw⟩
      refine ⟨hw, ?_⟩
      rw [hπn w hw]; exact he
  have hsix : ∀ I, A.F.IsAdmissibleIdeal A.space I → F'.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space I) ∧ (A.IsStableIdeal I → c'.IsStable F'.X (Desingularization.LogRegularModels.pullback A.space I)) ∧
      ∀ w ∈ F'.tube F'.X, Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w = A.idealNorm I w ∧
        ∀ R, IsCenterOnNormalizedBlowup F' (Desingularization.LogRegularModels.pullback A.space I) w R ↔ IsCenterOnNormalizedBlowup A.F (mulIdeal I J) w R := by
    intro I hI
    have hQ : A.F.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space I) := L.model.pullbackIdealQuasiCoherent A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space J) F'.X I hMod h.op hI
    have hQ' : F'.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space I) := by
      refine ⟨hQ.1, h.G_eq ▸ hQ.2.1, fun R hR => ?_⟩
      rw [hpullV R hR]; exact hQ.2.2 R hR
    refine ⟨hQ', fun hS => ⟨hQ', ?_⟩, fun w hw => ⟨hnm I hI.1 w hw, fun R => ?_⟩⟩
    · have := (FC.stability.pullI A.c (V := A.space) (W := F'.X) hXv A.F.inv hVv hinvV hOver hEqv).1
        ⟨hS.1.1, hS.1.2.1, hS.2⟩
      exact LocalizedFrameCompatibility.isStable_right_of_isStable_left h.lifts _ this.2.2
    · have hNI : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.pullback A.space I) :=
        (L.idls.pull_idl hXv (FrameTransport.isOpenSubspace_self L.var hNv) hNX hI.1).1
      have e1 : Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.LogRegularModels.pullback A.space I) = {R' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.pullback A.space I) | ∃ R ∈ F'.X, Desingularization.LogRegularModels.Dominates R' R} :=
        (L.normalizedBlowupChartDescription.res hNv hNI h.op).1
      have hmul := L.nbl2.mul hXv hJCoherent hI.1
      have e2 : Desingularization.LogRegularModels.normalizedBlowup A.F.X (mulIdeal I J) = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.pullback A.space I) := hmul.2.symm.trans hmul.1
      show R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.LogRegularModels.pullback A.space I) ∧ w.HasCenter R ↔ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X (mulIdeal I J) ∧ w.HasCenter R
      rw [e1, e2]
      exact LocalizedFrameCompatibility.mem_normalizedBlowup_dominates_and_hasCenter_iff L.valuation_point hNv hVN (hcen w hw) _ R
  have hseven : ∀ I', c'.IsStable F'.X I' → ∃ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStableIdeal I ∧ ∀ w ∈ F'.tube F'.X,
      A.idealNorm I w = A.idealNorm J w ^ d * Desingularization.LogRegularModels.idealNorm F'.X I' w ∧ ∀ R, IsCenterOnNormalizedBlowup F' I' w R ↔ IsCenterOnNormalizedBlowup A.F I w R := by
    intro I' hS
    rcases Set.eq_empty_or_nonempty F'.X with he | hne
    · refine ⟨J, 0, h.st, fun w hw => ?_⟩
      have := hw.1
      rw [he] at this
      exact this.elim
    have hI'1 : Desingularization.LogRegularModels.IsCoherentIdeal F'.X I' := hS.1.1
    have hInv' : ChainFamilyStability.IsStable A.c F'.X I' := ⟨hI'1, h.G_eq ▸ hS.1.2.1, LocalizedFrameCompatibility.isStable_left_of_isStable_right h.lifts _ hS.2⟩
    have hSI := (FC.stability.icl_rad A.c hVv hinvV hEqv hInv').1
    have hcos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (BirationalAlgebra.integralClosureIdeal I') A.piIdeal := by
      intro R hR
      rw [← hpullV R hR]
      exact (hS.1.2.2 R hR).trans (LocalizedFrameCompatibility.radical_subset_radical_integralClosureIdeal L.icl)
    obtain ⟨I, d, hSt, hnblI, hpI⟩ := FC.extUp A J F'.X (BirationalAlgebra.integralClosureIdeal I') h.st h.op hne hSI hcos
    have hQJ : A.F.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space J) := L.model.pullbackIdealQuasiCoherent A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space J) F'.X J hMod h.op h.st.1
    have hpow : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (powIdeal (Desingularization.LogRegularModels.pullback A.space J) d) := ((L.model.qops hMod h.op hQJ hQJ).2.2.1 d).1
    have hicl : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (BirationalAlgebra.integralClosureIdeal I') := L.icl.idl hI'1
    refine ⟨I, d, hSt, fun w hw => ⟨?_, fun R => ?_⟩⟩
    · obtain ⟨R₁, hR₁, hc₁⟩ := hcen w hw
      have hwc : ∃ R ∈ F'.X, w.HasCenter R := ⟨R₁, hR₁, hc₁⟩
      have e1 : A.idealNorm I w = Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w := (hnm I hSt.1.1 w hw).symm
      rw [e1, LocalizedFrameCompatibility.idealNorm_congr (J' := mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback A.space J) d) (BirationalAlgebra.integralClosureIdeal I')) hpI w,
        (L.valuation_point.norm_ops hVv hpow hicl hwc).1, (L.valuation_point.norm_ops hVv hQJ.1 hQJ.1 hwc).2.2.1 d,
        (L.valuation_point.norm_ops hVv hI'1 hI'1 hwc).2.2.2.1, hnm J hJCoherent w hw]
    · have hC := L.closeGen hNv hVv hicl
      have hres : Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.LogRegularModels.extendByClosure F'.X (BirationalAlgebra.integralClosureIdeal I')) =
          {R' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.extendByClosure F'.X (BirationalAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Desingularization.LogRegularModels.Dominates R' R} :=
        (L.normalizedBlowupChartDescription.res hNv hC.1 h.op).1
      have hc1 : Desingularization.LogRegularModels.normalizedBlowup F'.X (Desingularization.LogRegularModels.extendByClosure F'.X (BirationalAlgebra.integralClosureIdeal I')) = Desingularization.LogRegularModels.normalizedBlowup F'.X (BirationalAlgebra.integralClosureIdeal I') := L.normalizedBlowupChartDescription.congr hC.2.1
      have hc2 : Desingularization.LogRegularModels.normalizedBlowup F'.X I' = Desingularization.LogRegularModels.normalizedBlowup F'.X (BirationalAlgebra.integralClosureIdeal I') :=
        L.nbl2.icl hVv hI'1 hicl (fun _ _ => L.icl.span.2.2.2.symm)
      have e : Desingularization.LogRegularModels.normalizedBlowup F'.X I' =
          {R' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.extendByClosure F'.X (BirationalAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Desingularization.LogRegularModels.Dominates R' R} := by
        rw [hc2, ← hc1, hres]
      have e2 : Desingularization.LogRegularModels.normalizedBlowup A.F.X I = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space J) (Desingularization.LogRegularModels.extendByClosure F'.X (BirationalAlgebra.integralClosureIdeal I')) := hnblI
      show R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X I' ∧ w.HasCenter R ↔ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.F.X I ∧ w.HasCenter R
      rw [e, e2]
      exact LocalizedFrameCompatibility.mem_normalizedBlowup_dominates_and_hasCenter_iff L.valuation_point hNv hVN (hcen w hw) _ R
  exact ⟨htube, htube2, hL, hpull, hsix, hseven⟩

end Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
