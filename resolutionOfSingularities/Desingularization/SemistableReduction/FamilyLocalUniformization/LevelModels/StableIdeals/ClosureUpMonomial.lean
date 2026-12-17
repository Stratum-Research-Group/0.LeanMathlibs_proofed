import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.SncBlowups.StableIdealBelowStratum
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
universe u

theorem closureUpMonomialOnClosureLePhiLocus_of_invariantOpenIsLevelFrame (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (hInvariantOpenLevelFrame : Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk) :
    Desingularization.SemistableReduction.LevelSubrings.ClosureUpMonomialOnClosureLePhiLocus kk := by
  intro B φ N E I l ξ I₂ F' c' hπ' J hG hS hX' hL hJ _ hmono R hR
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hM := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hGr := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties kk
  have hMonomialIdealProps := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.monomialIdealProperties kk p 0 hE
  have hStableIntClosureExt := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableIntegralClosureAndExtension kk p 0 hE
  have hNv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var B.F.var hS.st.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv.1
  have hWinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) := hNv.2.2.2 B.F.G B.F.inv hS.st.1.2.1
  obtain ⟨F₂, c₂, pp, hπ₂, fx, uv, hX₂, hL₂, -, -, -⟩ := hInvariantOpenLevelFrame B φ N E I₂ (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) hG hS.st hS.iso
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hW) hWinv ⟨⊤, hV.top hW⟩
  have hπeq : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, F₂.π R = B.piIdeal R := by
    intro R hR
    rw [hπ₂]
    show Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R
    rw [B.hπ]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    exact (Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R ⟨R₀, hR₀, hd⟩).symm
  have hAmO : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂) F₂.X := by rw [hX₂]; exact hS.openM.1
  have hAmI : F₂.G.IsCoveredByInvariantCharts (Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂) := by rw [hL₂.G_eq]; exact hS.openM.2
  have hApO : Desingularization.LogRegularModels.IsOpenSubspace F'.X F₂.X := by rw [hX₂, hX']; exact hS.openP.1
  have hApI : F₂.G.IsCoveredByInvariantCharts F'.X := by rw [hL₂.G_eq, hX']; exact hS.openP.2
  have hV₀open : Desingularization.LogRegularModels.IsOpenSubspace (F'.X ∩ Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂) F₂.X := hV.inter hApO hAmO
  have hV₀inv := hGr.interInv B.K B.j F₂.G _ _ hApI hAmI
  have good2 : ∀ R ∈ Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂, Desingularization.LogRegularModels.IsLogRegular F₂.π R := fun R hR =>
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_congr (hπeq R hR.1) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLogRegular_of_isRegularWithNormalCrossings (hS.fa R hR).1)
  have eπ : ∀ R ∈ F'.X, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback F₂.X F₂.π R := fun R hR => by
    rw [hI.pull_self F'.var F'.idl hR, hI.pull_self F₂.var F₂.idl (hApO.1 hR), hπ', hπ₂]
  have qV₀ : ∀ I' : Desingularization.LogRegularModels.IdealSheaf kk B.K, c'.IsStable F'.X I' → F₂.IsAdmissibleIdeal (F'.X ∩ Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂) I' := by
    intro I' hQ
    refine ⟨Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isCoherentIdeal_of_subset hQ.1.1 Set.inter_subset_left, ?_, fun R hR => ?_⟩
    · have h := hQ.1.2.1
      rw [hL.G_eq, ← hL₂.G_eq] at h
      exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isInvariantIdeal_of_subset h Set.inter_subset_left
    · rw [← eπ R hR.1]
      exact hQ.1.2.2 R hR.1
  have hiclSt : c'.IsStable F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) :=
    ((hStableIntClosureExt B.K B.j F' F'.X F'.X c' (hM.self F').1 (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV F'.var) F'.inv).1 J hJ).1
  have hMF₂ := hMonomialIdealProps (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F₂ c₂ pp hπ₂ fx uv)
  have hmonoIcl := hMF₂.1 _ J hV₀open hV₀inv (fun R h => good2 R h.2) (qV₀ J hJ)
    (fun R h => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_congr (by rw [hπ₂, hπ']) rfl (hmono R h.1 h.2.2))
  have htop : (⊤ : Subalgebra kk B.K) ∈ Desingularization.SemistableReduction.LevelSubrings.closureLePhiLocus B φ I l I₂ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.mem_of_isOpenSubspace_of_le hB hV hW hS.openM.1 hR (hV.top hW) le_top
  have hmonoCl := hMF₂.2.1 _ _ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) hAmO hAmI good2 ⟨Set.inter_subset_right, hV₀open.2⟩ hV₀inv
    ⟨⊤, hV.top F'.var, htop⟩ (qV₀ _ hiclSt) hmonoIcl
  refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_congr (hπeq R hR.1).symm ?_ (hmonoCl R hR)
  ext f
  constructor
  · rintro ⟨hfR, hf⟩
    exact ⟨hfR, fun R' hR' hle => hf R' hR'.1 hle⟩
  · rintro ⟨hfR, hf⟩
    exact ⟨hfR, fun R' hR' hle => hf R' ⟨hR', Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.mem_of_isOpenSubspace_of_le hB hV hW hS.openM.1 hR (hX₂ ▸ hApO.1 hR') hle⟩ hle⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
