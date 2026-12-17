import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedBlowupCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem localizationProperties_of_codimBoundOfLift (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (hc : BallFamilies.CodimBoundOfLift vk) : LocalizationProperties vk := by
  intro A J F' c' h
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hJCoherent : IsCoherentIdealSheaf A.variety J := h.st.1.1
  have hNv : IsSeparatedVariety (normalizedBlowup A.variety J) := (L.normalizedBlowup_properties.var hXv hJCoherent).1
  have hNX : CommutativeAlgebra.IsOver (normalizedBlowup A.variety J) A.variety := (L.normalizedBlowup_properties.var hXv hJCoherent).2.1.1
  have hVv : IsSeparatedVariety F'.X := F'.var
  have hVN : F'.X ⊆ normalizedBlowup A.variety J := h.op.1
  have hMod : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety J) := ⟨J, h.st.1, rfl⟩
  have hmv := L.model.var hMod
  have hOver : CommutativeAlgebra.IsOver F'.X A.variety := by
    intro R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h.op.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hinvV : A.F.G.IsCoveredByHomogeneousCharts F'.X := h.G_eq ▸ F'.inv
  have hEqv : BallFamilies.IsEquivariant A.c F'.X := fun R hR =>
    (FC.chainProperties.isEquivariant_and_isEquivariant_blowup A.c (V := A.variety) hXv A.F.inv ⟨h.st.1.1, h.st.1.2.1, h.st.2⟩).2 R (hVN hR)
  have htube : F'.tube F'.X = A.F.tube F'.X := by
    ext w
    constructor
    · rintro ⟨hwR, h1, R, hR, hcR⟩
      rw [h.π_eq _ hwR] at h1
      have := (hmv.2.2.2.2.2 w.R).1 ⟨hVN hwR, h1⟩
      exact ⟨this.1, this.2, R, hR, hcR⟩
    · rintro ⟨hwR, h1, R, hR, hcR⟩
      have h2 := (hmv.2.2.2.2.2 w.R).2 ⟨hwR, h1⟩
      have hsp : w.R ∈ spec R := (L.var.gen hNv (hVN hR)).2 ⟨h2.1, hcR.1⟩
      obtain ⟨B, -, hRB, hBV⟩ := h.op.2 R hR
      have hwV : w.R ∈ F'.X := hBV (L.base.trans hRB hsp)
      refine ⟨hwV, ?_, R, hR, hcR⟩
      rw [h.π_eq _ hwV]
      exact h2.2
  have hcen : ∀ w ∈ F'.tube F'.X, ∃ R ∈ F'.X, w.HasCenter R := fun w hw => hw.2.2
  have htube2 : F'.tube F'.X ⊆ A.F.tube A.variety := by
    intro w hw
    have hw' := hw
    rw [htube] at hw'
    obtain ⟨hwR, h1, R, hR, hcR⟩ := hw'
    obtain ⟨R₀, hR₀, hd⟩ := hOver R hR
    exact ⟨hwR, h1, R₀, hR₀, LocalizationProperties.hasCenter_of_dominates hcR hd⟩
  have hnm : ∀ I, IsCoherentIdealSheaf A.variety I → ∀ w ∈ F'.tube F'.X, idealNorm F'.X (pullback A.variety I) w = idealNorm A.variety I w := by
    intro I hI w hw
    obtain ⟨R, hR, hcR⟩ := hcen w hw
    rw [L.valuation_point.norm_res hNv hVN ⟨R, hR, hcR⟩, L.valuation_point.norm_pull hXv hNv hNX hI ⟨R, hVN hR, hcR⟩]
  have hπn : ∀ w ∈ F'.tube F'.X, idealNorm F'.X F'.π w = idealNorm A.F.X A.F.π w := by
    intro w hw
    rw [LocalizationProperties.idealNorm_congr h.π_eq w]
    exact hnm _ A.F.idl w hw
  have hpull : ∀ R, CommutativeAlgebra.IsLocalSubalgebra R → (∃ z ∈ F'.X, Dominates R z) →
      pullback F'.X F'.π R = A.boundaryIdeal R ∧ ∀ I, pullback F'.X (pullback A.variety I) R = pullback A.variety I R := by
    intro R hR hz
    refine ⟨?_, fun I => L.idls.pull_pull hXv hVv hOver hR hz⟩
    rw [ExistsLocalization.pullbackIdeal_congr h.π_eq]
    exact L.idls.pull_pull hXv hVv hOver hR hz
  have hpullV : ∀ R ∈ F'.X, pullback F'.X F'.π R = A.boundaryIdeal R := fun R hR =>
    (hpull R (ExistsLocalization.isLocalRing_of_mem L.base hVv hR) ⟨R, hR, le_rfl, subset_rfl⟩).1
  have hL : F'.normalizedTube = A.F.normalizedTube ∩ F'.tube F'.X := by
    ext w
    constructor
    · rintro ⟨hw, he⟩
      refine ⟨⟨htube2 hw, ?_⟩, hw⟩
      rw [← hπn w hw]; exact he
    · rintro ⟨⟨-, he⟩, hw⟩
      refine ⟨hw, ?_⟩
      rw [hπn w hw]; exact he
  have hcod : ∀ m, A.CodimLE m → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m := by
    intro m hm
    refine hc A.F F' A.variety A.variety A.c c' m (L.model.self A.F).1 (ExistsLocalization.isOpenSubspace_self L.var hXv) A.F.inv h.G_eq hOver
      hEqv h.lifts ?_ hm
    intro R hR f hf
    have hsub := L.idls.at_pt (ExistsLocalization.isOpenSubspace_self L.var hVv) F'.idl hR
    refine LocalizationProperties.mem_radical_of_mem_span (hsub.1 hf) ?_
    rw [← h.π_eq R hR, hsub.2.1]; exact hf
  have hsix : ∀ I, A.F.IsAdmissibleIdeal A.variety I → F'.IsAdmissibleIdeal F'.X (pullback A.variety I) ∧ (A.IsStableIdeal I → c'.IsStableIdeal F'.X (pullback A.variety I)) ∧
      ∀ w ∈ F'.tube F'.X, idealNorm F'.X (pullback A.variety I) w = A.idealNorm I w ∧
        ∀ R, IsCenterOnModel F' (pullback A.variety I) w R ↔ IsCenterOnModel A.F (idealMul I J) w R := by
    intro I hI
    have hQ : A.F.IsAdmissibleIdeal F'.X (pullback A.variety I) := L.model.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.variety J) F'.X I hMod h.op hI
    have hQ' : F'.IsAdmissibleIdeal F'.X (pullback A.variety I) := by
      refine ⟨hQ.1, h.G_eq ▸ hQ.2.1, fun R hR => ?_⟩
      rw [hpullV R hR]; exact hQ.2.2 R hR
    refine ⟨hQ', fun hS => ⟨hQ', ?_⟩, fun w hw => ⟨hnm I hI.1 w hw, fun R => ?_⟩⟩
    · have := (FC.stability.pullI A.c (V := A.variety) (W := F'.X) hXv A.F.inv hVv hinvV hOver hEqv).1
        ⟨hS.1.1, hS.1.2.1, hS.2⟩
      exact LocalizationProperties.stabilizesIdeal_right_of_forall₂ h.lifts _ this.2.2
    · have hNI : IsCoherentIdealSheaf (normalizedBlowup A.variety J) (pullback A.variety I) :=
        (L.idls.pull_idl hXv (ExistsLocalization.isOpenSubspace_self L.var hNv) hNX hI.1).1
      have e1 : normalizedBlowup F'.X (pullback A.variety I) = {R' ∈ normalizedBlowup (normalizedBlowup A.variety J) (pullback A.variety I) | ∃ R ∈ F'.X, Dominates R' R} :=
        (L.normalizedBlowup_properties.res hNv hNI h.op).1
      have hmul := L.nbl2.mul hXv hJCoherent hI.1
      have e2 : normalizedBlowup A.F.X (idealMul I J) = normalizedBlowup (normalizedBlowup A.variety J) (pullback A.variety I) := hmul.2.symm.trans hmul.1
      show R ∈ normalizedBlowup F'.X (pullback A.variety I) ∧ w.HasCenter R ↔ R ∈ normalizedBlowup A.F.X (idealMul I J) ∧ w.HasCenter R
      rw [e1, e2]
      exact LocalizationProperties.normalizedBlowup_dominating_hasCenter_iff L.valuation_point hNv hVN (hcen w hw) _ R
  have hseven : ∀ I', c'.IsStableIdeal F'.X I' → ∃ (I : IdealSheaf vk A.K) (d : ℕ), A.IsStableIdeal I ∧ ∀ w ∈ F'.tube F'.X,
      A.idealNorm I w = A.idealNorm J w ^ d * idealNorm F'.X I' w ∧ ∀ R, IsCenterOnModel F' I' w R ↔ IsCenterOnModel A.F I w R := by
    intro I' hS
    rcases Set.eq_empty_or_nonempty F'.X with he | hne
    · refine ⟨J, 0, h.st, fun w hw => ?_⟩
      have := hw.1
      rw [he] at this
      exact this.elim
    have hI'1 : IsCoherentIdealSheaf F'.X I' := hS.1.1
    have hInv' : BallFamilies.IsStable A.c F'.X I' := ⟨hI'1, h.G_eq ▸ hS.1.2.1, LocalizationProperties.stabilizesIdeal_left_of_forall₂ h.lifts _ hS.2⟩
    have hSI := (FC.stability.icl_rad A.c hVv hinvV hEqv hInv').1
    have hcos : IsCosupportedIn F'.X (CommutativeAlgebra.integralClosureIdeal I') A.boundaryIdeal := by
      intro R hR
      rw [← hpullV R hR]
      exact (hS.1.2.2 R hR).trans (LocalizationProperties.radical_subset_radical_integralClosureIdeal L.icl)
    obtain ⟨I, d, hSt, hnblI, hpI⟩ := FC.extUp A J F'.X (CommutativeAlgebra.integralClosureIdeal I') h.st h.op hne hSI hcos
    have hQJ : A.F.IsAdmissibleIdeal F'.X (pullback A.variety J) := L.model.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.variety J) F'.X J hMod h.op h.st.1
    have hpow : IsCoherentIdealSheaf F'.X (idealPow (pullback A.variety J) d) := ((L.model.qops hMod h.op hQJ hQJ).2.2.1 d).1
    have hicl : IsCoherentIdealSheaf F'.X (CommutativeAlgebra.integralClosureIdeal I') := L.icl.idl hI'1
    refine ⟨I, d, hSt, fun w hw => ⟨?_, fun R => ?_⟩⟩
    · obtain ⟨R₁, hR₁, hc₁⟩ := hcen w hw
      have hwc : ∃ R ∈ F'.X, w.HasCenter R := ⟨R₁, hR₁, hc₁⟩
      have e1 : A.idealNorm I w = idealNorm F'.X (pullback A.variety I) w := (hnm I hSt.1.1 w hw).symm
      rw [e1, LocalizationProperties.idealNorm_congr (J' := idealMul (idealPow (pullback A.variety J) d) (CommutativeAlgebra.integralClosureIdeal I')) hpI w,
        (L.valuation_point.norm_ops hVv hpow hicl hwc).1, (L.valuation_point.norm_ops hVv hQJ.1 hQJ.1 hwc).2.2.1 d,
        (L.valuation_point.norm_ops hVv hI'1 hI'1 hwc).2.2.2.1, hnm J hJCoherent w hw]
    · have hC := L.closeGen hNv hVv hicl
      have hres : normalizedBlowup F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (CommutativeAlgebra.integralClosureIdeal I')) =
          {R' ∈ normalizedBlowup (normalizedBlowup A.variety J) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (CommutativeAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Dominates R' R} :=
        (L.normalizedBlowup_properties.res hNv hC.1 h.op).1
      have hc1 : normalizedBlowup F'.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (CommutativeAlgebra.integralClosureIdeal I')) = normalizedBlowup F'.X (CommutativeAlgebra.integralClosureIdeal I') := L.normalizedBlowup_properties.congr hC.2.1
      have hc2 : normalizedBlowup F'.X I' = normalizedBlowup F'.X (CommutativeAlgebra.integralClosureIdeal I') :=
        L.nbl2.icl hVv hI'1 hicl (fun _ _ => L.icl.span.2.2.2.symm)
      have e : normalizedBlowup F'.X I' =
          {R' ∈ normalizedBlowup (normalizedBlowup A.variety J) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (CommutativeAlgebra.integralClosureIdeal I')) | ∃ R ∈ F'.X, Dominates R' R} := by
        rw [hc2, ← hc1, hres]
      have e2 : normalizedBlowup A.F.X I = normalizedBlowup (normalizedBlowup A.variety J) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom F'.X (CommutativeAlgebra.integralClosureIdeal I')) := hnblI
      show R ∈ normalizedBlowup F'.X I' ∧ w.HasCenter R ↔ R ∈ normalizedBlowup A.F.X I ∧ w.HasCenter R
      rw [e, e2]
      exact LocalizationProperties.normalizedBlowup_dominating_hasCenter_iff L.valuation_point hNv hVN (hcen w hw) _ R
  exact ⟨htube, htube2, hL, hpull, hcod, hsix, hseven⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
