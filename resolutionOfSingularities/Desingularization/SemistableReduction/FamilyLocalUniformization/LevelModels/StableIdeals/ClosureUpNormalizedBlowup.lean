import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.SncBlowups.PartialPrincipalization
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureOfStable
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem closureUpIsNormalizedBlowup (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.ClosureUpIsNormalizedBlowup kk := by
  intro B φ N E I F' c' hG hIso hL I' hI' hone
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hIc := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hN2 := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties kk
  have hM := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hStableIntClosureExt := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableIntegralClosureAndExtension kk p 0 hE
  have hLF := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE
  have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv := hN.var hX hL.st.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hNv.1
  have hmW : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ⟨I, hL.st.1, rfl⟩
  have hop : Desingularization.LogRegularModels.IsOpenSubspace F'.X (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hL.op
  have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
  have hinv : B.F.G.IsCoveredByInvariantCharts F'.X := hL.G_eq ▸ F'.inv
  obtain ⟨-, -, -, hpull, -, -⟩ := hLF B I F' c' hL
  have hqI : B.F.IsAdmissibleIdeal F'.X I' := by
    refine ⟨hI'.1.1, hL.G_eq ▸ hI'.1.2.1, fun R hR => ?_⟩
    have h := hI'.1.2.2 R hR
    rwa [(hpull R (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isLocalSubalgebra_of_mem hB F'.var hR) ⟨R, hR, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.dominates_refl R⟩).1] at h
  have hq : B.F.IsAdmissibleIdeal F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') := (hM.qops hmW hop hqI hqI).2.2.2.1
  obtain ⟨hqc, hceq⟩ := hM.closeUp B.K B.j B.F (Desingularization.LogRegularModels.normalizedBlowup B.space I) F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') hmW hop hne hinv hq
  have hSS' : ∀ m' ∈ c'.M, m'.IsStrictlyStable F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') :=
    ((hStableIntClosureExt B.K B.j F' F'.X F'.X c' (hM.self F').1 (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV F'.var) F'.inv).1 I' hI').2
  have hSI : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable B.c F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') := by
    refine ⟨hq.1, fun R hR q hq' => ?_⟩
    rcases hq' with rfl | ⟨m, hm, hp⟩
    · exact (hT.invIdl_iff B.c.isTor hinv hq.1).1 hq.2.1 R hR
    · obtain ⟨m', hm', hmm⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves.exists_mem_of_forall₂_of_mem_left hL.lifts m hm
      exact hSS' m' hm' R hR q (hmm R hR ▸ hp)
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') B.piIdeal := fun R hR => hq.2.2 R hR
  obtain ⟨I'', d, hSt, heq, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictlyStableIdealExtends kk p 0 hE) B I F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') hL.st hop hne hSI hcos
  refine ⟨I'', hSt, ?_, heq, ?_⟩
  · intro R hR h1
    have hRW : R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I := hIso R hR h1
    rw [heq]
    have hφQ := hG.set.1.phi.1
    have hpQ := hM.pullbackIdealQuasiCoherent B.K B.j B.F (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.normalizedBlowup B.space I) φ hmW (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hV hW) hφQ
    have h1R : (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R := by
      rw [hI.pull_self hX hφQ.1 hR]; exact h1
    have h1J : (1 : B.K) ∈ Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') R := by
      refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
      have h1' : (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R' := by
        rw [hI.gen hW hpQ.1 hRW (hop.1 hR') hle]
        exact Submodule.subset_span h1R
      exact Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves.mem_integralClosureIdeal_of_mem hIc (hone R' hR' h1')
    refine (hN.of_princ hW hqc.1 hRW).2 ⟨1, ?_⟩
    exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.eq_spanIn_one_of_one_mem (fun f hf => hf.1) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_eq_of_isCoherentIdeal hI hV hW hqc.1 hRW) h1J
  · rw [heq, ← (hN.res hW hqc.1 hop).1, hN.congr hceq]
    refine hN2.icl F'.var hI'.1.1 (hIc.idl hI'.1.1) fun R _ => ?_
    exact ((hIc.span).2.2.2).symm

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
