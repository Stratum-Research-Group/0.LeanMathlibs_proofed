import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MatchedRefinement
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPullback
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFrameExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdeal
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

theorem cosupportedInUniformizer {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CosupportInUniformizerOfAdmissibleIdeal g := by
  intro B J hJ R hR x hx
  refine hJ.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, ?_⟩)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.boundaryIdeal_eq_uniformizerIdeal B R hR]
  exact hx

theorem principalHorizontal_of_idealSheafProperties {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PullbackPrincipalAtHorizontal g := by
  intro K _ _ X a J' hX hJ hc R hR hv
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hv ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, h⟩
  have hU₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (algebraMap g.Eb K g.π) := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isUnitIn_of_dominates hd (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R₀) hU
  have hat := hI.at_pt (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hX) hJ hR₀
  obtain ⟨-, n, hn⟩ := hc R₀ hR₀ (Submodule.subset_span rfl : algebraMap g.Eb K g.π ∈ Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R₀)
  rw [hat.2.1] at hn
  have h1 : (1 : K) ∈ J' R₀ := by
    rw [← hat.2.1]
    rw [← hat.2.1] at hn
    have hm := Submodule.smul_mem (Submodule.span R₀ (J' R₀)) (⟨_, R₀.pow_mem hU₀.2.2 n⟩ : R₀) hn
    rw [Subalgebra.smul_def, smul_eq_mul, ← mul_pow, inv_mul_cancel₀ hU₀.2.1, one_pow] at hm
    exact hm
  refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro f ⟨R₁, hR₁, hd₁, hf⟩
    have hfR : f ∈ R := hd₁.1 ((hI.at_pt (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hX) hJ hR₁).1 hf)
    have hm := Submodule.smul_mem (Submodule.span R {(1 : K)}) (⟨f, hfR⟩ : R) (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
    exact hm
  · refine Submodule.span_le.2 ?_
    rintro f rfl
    exact Submodule.subset_span ⟨R₀, hR₀, hd, h1⟩

theorem principalOverBase_of_idealSheafProperties {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PullbackPrincipalOfPrincipalBelow g := by
  intro K _ _ X I 𝔨 J' hX h1 h2 hp R hR
  have hRl := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isLocalSubalgebra_of_mem hB hV h2 hR
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
  have hR₁l := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isLocalSubalgebra_of_mem hB hV h1 hR₁
  obtain ⟨γ, hγ⟩ := hp R₁ hR₁
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR₁
  rw [hI.pull_at hX hR₀ hR₁l hd₀] at hγ
  refine ⟨γ, ?_⟩
  rw [hI.pull_at hX hR₀ hRl (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.dominates_trans hd hd₀), ← Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.span_span_of_le hd.1 (J' R₀), hγ,
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.span_span_of_le hd.1]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
