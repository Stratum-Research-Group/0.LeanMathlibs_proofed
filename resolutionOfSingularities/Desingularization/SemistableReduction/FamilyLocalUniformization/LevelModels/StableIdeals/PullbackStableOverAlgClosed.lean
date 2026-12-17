import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.VerticalSettingOfPullbackStable
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ClosureUpNormalizedBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.SncBlowups.StableIdealBelowStratum
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
universe u

theorem sigmaPullbackStable (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SigmaPullbackStable kk := by
  intro B φ N E I l ξ r I₂ F' c' pp hπ fx uv α hG hI' hIso _ _ hl _ hS hX hLoc hG' _ _ _
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hStrictStabilityProps := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE
  have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableUnderAddMulPow kk p 0 hE
  have hStabilityProperties := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stabilityProperties kk p 0 hE
  have hCh := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.chainFamilyProperties kk p 0 hE
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI'.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.1
  have hWinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.2.2.2 B.F.G B.F.inv hI'.1.2.1
  obtain ⟨F₁, c₁, pp₁, hπ₁, fx₁, uv₁, hX₁, hL₁, hG₁, hStr, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantOpenIsLevelFrame p kk B φ N E I (Desingularization.LogRegularModels.normalizedBlowup B.space I) hG hI' hIso
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hW) hWinv ⟨⊤, hV.top hW⟩
  have hcl : ∀ ξ' ∈ l, (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁).IsStableIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable c₁ (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ') := by
    intro ξ' hξ'
    obtain ⟨r', hr', hst⟩ := hl ξ' hξ'
    have h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumClosureCut_of_isAlgClosed p kk (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁) (Desingularization.LogRegularModels.pullback B.space φ) N (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) ξ' r' hG₁
      ((hStr ξ' r').2 ⟨hIso ξ' hst.1 hst.2.1, hst⟩) hr'
    exact ⟨h.2.2.1, h.2.1⟩
  have hσ : ∀ l' : List (Subalgebra kk B.K), (∀ ξ' ∈ l', ξ' ∈ l) →
      (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁).IsStableIdeal (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l') ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable c₁ (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l') := by
    intro l'
    induction l' with
    | nil => exact fun _ => ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.oneIdealStableModelEq p kk (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁)).1, (hStrictStabilityProps (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁)).2.2.2.1⟩
    | cons ξ' t ih =>
      intro hsub
      have h1 := hcl ξ' (hsub ξ' List.mem_cons_self)
      have h2 := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      exact ⟨((hSO B.K B.j F₁ c₁).2 _ _ h1.1 h2.1).2.1, ((hStrictStabilityProps (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₁ c₁ pp₁ hπ₁ fx₁ uv₁)).2.2.2.2.1 _ _ h1.2 h2.2).1⟩
  obtain ⟨hσSt, hσSS⟩ := hσ l fun _ h => h
  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver F'.X F₁.X := by
    intro R hR
    rw [hX₁]
    exact hS.ovr R (hX ▸ hR : R ∈ Desingularization.SemistableReduction.LevelSubrings.phiLeClosureLocus B φ I l I₂).1
  have hloc' : ∀ R ∈ F'.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R hR => Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB F'.var hR
  have ht₁ : c₁.tor = B.c.tor := Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift.eq_of_isTorusPresentation c₁.isTor (by rw [hL₁.G_eq]; exact B.c.isTor)
  have ht' : c'.tor = B.c.tor := Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift.eq_of_isTorusPresentation c'.isTor (by rw [hLoc.G_eq]; exact B.c.isTor)
  have hMem1 : ∀ R ∈ F'.X, ∀ q, Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsChainPresentation c₁ R q → Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsChainPresentation c' R q := by
    rintro R hR q (rfl | ⟨m₁, hm₁, i, hi, R₀, hR₀, hd⟩)
    · exact Or.inl (ht₁.trans ht'.symm)
    · obtain ⟨m, hm, hAt₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hL₁.lifts hm₁
      have h0 : q ∈ m₁.presAt R₀ := ⟨i, hi, R₀, hR₀, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_refl R₀⟩
      rw [hAt₁ R₀ ((m₁.chart i).2.1 hR₀)] at h0
      obtain ⟨i', hi', R₀', hR₀', hd'⟩ := h0
      obtain ⟨m', hm', hAt'⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves.exists_mem_of_forall₂_of_mem_left hLoc.lifts m hm
      refine Or.inr ⟨m', hm', ?_⟩
      rw [hAt' R hR]
      exact ⟨i', hi', R₀', hR₀', Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd hd'⟩
  have hMem2 : ∀ R ∈ F'.X, ∀ q, (q = c'.tor ∨ ∃ m ∈ c'.M, q ∈ m.presAt R) → Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsChainPresentation c₁ R q := by
    rintro R hR q (rfl | ⟨m', hm', hq⟩)
    · exact Or.inl (ht'.trans ht₁.symm)
    · obtain ⟨m, hm, hAt'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hLoc.lifts hm'
      rw [hAt' R hR] at hq
      obtain ⟨i, hi, R₀, hR₀, hd⟩ := hq
      obtain ⟨R₁, hR₁, hd₁⟩ := hOver R hR
      have hR₁' : R₁ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I := hX₁ ▸ hR₁
      obtain ⟨R₀'', hR₀'', -, -, -, -, -, -, hd₀⟩ := hR₁'
      have e : R₀ = R₀'' := hV.dom_eq hXv ((m.chart i).2.1 hR₀) hR₀'' (hloc' R hR) hd (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd₁ hd₀)
      obtain ⟨m₁, hm₁, hAt₁⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves.exists_mem_of_forall₂_of_mem_left hL₁.lifts m hm
      have h1 : q ∈ m₁.presAt R₁ := by
        rw [hAt₁ R₁ hR₁]
        exact ⟨i, hi, R₀, hR₀, e ▸ hd₀⟩
      obtain ⟨i₁, hi₁, R₂, hR₂, hd₂⟩ := h1
      exact Or.inr ⟨m₁, hm₁, i₁, hi₁, R₂, hR₂, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_trans hd₁ hd₂⟩
  have hφ' := hG'.set.1.phi
  have hEqv' : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsEquivariant c' F'.X := (hCh.isEquivariant_and_blowup_of_isStable c' F'.var F'.inv ⟨hφ'.1.1, hφ'.1.2.1, hφ'.2⟩).1
  have hEqv : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsEquivariant c₁ F'.X := fun R hR q hq => hEqv' R hR q (hMem1 R hR q hq)
  have hinv' : F₁.G.IsCoveredByInvariantCharts F'.X := by rw [hL₁.G_eq, ← hLoc.G_eq]; exact F'.inv
  have hSI := (hStabilityProperties.pullI c₁ F₁.var F₁.inv F'.var hinv' hOver hEqv).2 ⟨hσSt.1.1, fun R hR q hq => hσSS R hR q hq⟩
  have e : Desingularization.SemistableReduction.LevelSubrings.pullbackClosureIdealProd B I l = Desingularization.LogRegularModels.pullback F₁.X (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) := by
    show Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) = _
    rw [hX₁]
  rw [e]
  have hcos₁ : Desingularization.LogRegularModels.IsCosupportedIn F₁.X (Desingularization.SemistableReduction.LevelSubrings.closureIdealProd l) F₁.π := fun R hR => by
    have h := hσSt.1.2.2 R hR
    rwa [hI.pull_self F₁.var F₁.idl hR] at h
  have hcos := (hI.pull_idl F₁.var (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV F'.var) hOver hσSt.1.1).2.1 F₁.π hcos₁
  refine (hStrictStabilityProps (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv)).1 _ hSI.1 (fun R hR => ?_) (fun R hR q hq => hSI.2 R hR q (hMem2 R hR q hq))
  have h := hcos R hR
  rw [hπ₁, Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates F₁.X B.ϖ R (hOver R hR)] at h
  show F'.π R ⊆ _
  rw [hπ]
  exact h

theorem verticalSettingOnPhiLeClosureLocus_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.VerticalSettingOnPhiLeClosureLocus kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalSettingOnPhiLeClosureLocus_of_sigmaPullbackStable p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sigmaPullbackStable p kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
