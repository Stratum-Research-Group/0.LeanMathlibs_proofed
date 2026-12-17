import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodUpOverPerfectField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantOpenLevelFrame
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

section
variable (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] {K : Type u} [Field K] [Algebra kk K]

theorem mem_normalizedBlowup_of_one_mem {W : Desingularization.LogRegularModels.Model kk K} {J : Desingularization.LogRegularModels.IdealSheaf kk K} {S : Subalgebra kk K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hS : S ∈ W)
    (h1 : (1 : K) ∈ J S) : S ∈ Desingularization.LogRegularModels.normalizedBlowup W J := by
  have hat := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) hW) hJ hS
  refine ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).of_princ hW hJ hS).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · exact Submodule.mem_span_singleton.2 ⟨⟨x, hat.1 hx⟩, by rw [Subalgebra.smul_def]; exact mul_one x⟩
  · rw [← hat.2.1]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1) hx

theorem mem_and_one_mem_of_one_mem_pullback_normalizedBlowup {W : Desingularization.LogRegularModels.Model kk K} {φ I : Desingularization.LogRegularModels.IdealSheaf kk K} {ξ : Subalgebra kk K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hφ : Desingularization.LogRegularModels.IsCoherentIdeal W φ) (hI : Desingularization.LogRegularModels.IsCoherentIdeal W I)
    (hφI : ∀ R ∈ W, (1 : K) ∈ φ R → R ∈ Desingularization.LogRegularModels.normalizedBlowup W I) (hξ : ξ ∈ Desingularization.LogRegularModels.normalizedBlowup W I) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.pullback W φ ξ) : ξ ∈ W ∧ (1 : K) ∈ φ ξ := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdealSheaf := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup W I) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hW hI).1
  have hξl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv hξ
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hξ
  rw [hIdealSheaf.pull_at (J := φ) hW hR₀ hξl hd] at h1
  have hat := hIdealSheaf.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hW) hφ hR₀
  have h2 : (1 : K) ∈ φ R₀ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_of_one_mem_spanIn_of_dominates hB hξl hd hat.1 hat.2.1 h1
  have hR₀N := hφI R₀ hR₀ h2
  have he : ξ = R₀ := hVar.dom_eq hNv hξ hR₀N hξl ⟨le_rfl, subset_rfl⟩ hd
  subst he
  exact ⟨hR₀, h2⟩
end

theorem goodUnitLocusBlowupOfPrincipal_of_perfectBaseField {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUnitLocusBlowupOfPrincipal g := by
  intro A L B s 𝔨 φ 𝔢 hM hφ h𝔢 hG hφ𝔢
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.F.X := B.F.var
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.F.X 𝔢) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv h𝔢.1.1).1
  refine ⟨fun S' hS' R₀ hR₀ hd' => ?_, fun S' hS' hv h1 => ?_⟩
  · have hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S' := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv hS'
    obtain ⟨S, hS, -, -, -, -, -, -, hd⟩ := hS'
    obtain ⟨sp, 𝔰, -, -, -, -, hX⟩ := hM.sp
    have hS2 := hS
    rw [hX] at hS2
    obtain ⟨S₀, hS₀, -, -, -, -, -, -, hd₀⟩ := hS2
    have he : S₀ = L.comapSubalgebra R₀ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).dom_eq sp.var hS₀ (sp.sub R₀ hR₀.1) hl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_of_dominates hd hd₀) hd'
    exact Submodule.subset_span ⟨S, hS, hd, hG.up S hS R₀ hR₀ (he ▸ hd₀)⟩
  · obtain ⟨hS, h1'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_and_one_mem_of_one_mem_pullback_normalizedBlowup kk hXv hφ.1.1 h𝔢.1.1
      (fun R hR h => ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).of_princ hXv h𝔢.1.1 hR).2 (hφ𝔢 R hR h)) hS' h1
    exact hG.dn S' hS hv h1'

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
