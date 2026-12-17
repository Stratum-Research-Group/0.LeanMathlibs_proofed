import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.DescentToLargeLevels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.LogBlowupPositiveCharacteristic
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.SchemeModels.ValuationCenters

theorem pullback_span_subset_span {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] (W : Desingularization.LogRegularModels.Model kk Ks) (ϖ : Ks) (R : Subalgebra kk Ks) :
    Desingularization.LogRegularModels.pullback W (fun S => Desingularization.LogRegularModels.spanIn S {ϖ}) R ⊆ Desingularization.LogRegularModels.spanIn R {ϖ} := by
  refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
  rintro f ⟨R₀, -, hd, hf⟩
  exact Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_mono hd.1 {ϖ} hf

theorem isUnitIn_of_dominates {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] {S S₀ : Subalgebra kk Ks} {ϖ : Ks} (hϖ : ϖ ∈ S₀)
    (hd : Desingularization.LogRegularModels.Dominates S S₀) (hU : Desingularization.LogRegularModels.IsUnitIn S ϖ) : Desingularization.LogRegularModels.IsUnitIn S₀ ϖ := by
  by_contra h
  exact (hd.2 ⟨hϖ, h⟩).2 hU

theorem exists_ideal_normalizedBlowup_isUnitIn_or_isVertical (hDA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealLevelFormExists.{u}) (hNL : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfSpaceIsOfLevel.{u}) (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (I 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (hs : s.IsLogRegularOffSpecialFiber) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I) (hIc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X I (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K))
    (hIl : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X I) (hVv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I)) (hVl : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I))
    (h𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨) (h𝔨c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨 (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K))
    (h𝔨l : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨) (hWl : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨)) :
    ∃ (𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) (N : ℕ), Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔰 ∧ (∀ n, N ≤ n → ∀ S ∈ s.𝒳, L.formUniformizer ^ n ∈ 𝔰 S) ∧
      ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔰, (S ∈ s.𝒳 ∧ Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer) ∨
        ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R := by
  obtain ⟨𝔍, h𝔍, h𝔍c, hdn⟩ := hDA kk g K L X s I hV hI hIc hIl
  obtain ⟨s', hs'⟩ := hNL kk g K L X s I 𝔍 hV hI h𝔍 hdn hVl
  obtain ⟨𝔍', h𝔍', h𝔍'c, hdn'⟩ := hDA kk g K L _ s' 𝔨 hVv h𝔨 h𝔨c h𝔨l
  obtain ⟨s'', hs''⟩ := hNL kk g K L _ s' 𝔨 𝔍' hVv h𝔨 h𝔍' hdn' hWl
  obtain ⟨F', hX, hπ, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.frameOfSpreadingOutTrivialGrading p kk g K L X s hs
  have h𝔍F : Desingularization.LogRegularModels.IsCoherentIdeal F'.X 𝔍 := by rw [hX]; exact h𝔍
  have hQ1 : F'.IsAdmissibleIdeal F'.X 𝔍 := by
    refine ⟨h𝔍F, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isInvariantIdeal_of_grading_zero F'.G h𝔍F, fun R hR => ?_⟩
    rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem F'.var F'.idl hR, hπ]
    exact h𝔍c R (hX ▸ hR)
  have h𝔍'F : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup F'.X 𝔍) 𝔍' := by rw [hX, ← hs']; exact h𝔍'
  have hQ2 : F'.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F'.X 𝔍) 𝔍' := by
    refine ⟨h𝔍'F, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isInvariantIdeal_of_grading_zero F'.G h𝔍'F, fun R hR => ?_⟩
    rw [hπ]
    have hR' : R ∈ s'.𝒳 := by rw [hs', ← hX]; exact hR
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pullback_span_subset_span F'.X L.formUniformizer R).trans (h𝔍'c R hR')
  obtain ⟨𝔗, d, hQ, hnbl, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.blowupComposition kk) L.formField 0 F' 𝔍 𝔍' hQ1 hQ2
  have h𝔗 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔗 := by rw [← hX]; exact hQ.1
  have h𝔗c : Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔗 (fun S => Desingularization.LogRegularModels.spanIn S {L.formUniformizer}) := by
    intro R hR
    have hR' : R ∈ F'.X := by rw [hX]; exact hR
    have h := hQ.2.2 R hR'
    rw [Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem F'.var F'.idl hR', hπ] at h
    exact h
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.powMemOfIsCosupportedInSpan kk L.formField s.𝒳 𝔗 L.formUniformizer s.var h𝔗 s.pin h𝔗c
  refine ⟨𝔗, N, h𝔗, hN, fun S hS => ?_⟩
  have hS2 : S ∈ Desingularization.LogRegularModels.normalizedBlowup s'.𝒳 𝔍' := by rw [hs', ← hX, ← hnbl, hX]; exact hS
  have hS'' : S ∈ s''.𝒳 := by rw [hs'']; exact hS2
  by_cases hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer
  · have hS1 : S ∈ s'.𝒳 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memOfMemNormalizedBlowupOfOneMem kk L.formField s'.𝒳 𝔍' s'.var h𝔍' S hS2
      (fun S₀ hS₀ hd => hdn'.2 S₀ hS₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates (s'.pin S₀ hS₀) hd hU))
    have hS1' : S ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 := by rw [← hs']; exact hS1
    exact Or.inl ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memOfMemNormalizedBlowupOfOneMem kk L.formField s.𝒳 𝔍 s.var h𝔍 S hS1'
      (fun S₀ hS₀ hd => hdn.2 S₀ hS₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_dominates (s.pin S₀ hS₀) hd hU)), hU⟩
  · exact Or.inr (s''.vert S hS'' ⟨s''.pin S hS'', hU⟩)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
