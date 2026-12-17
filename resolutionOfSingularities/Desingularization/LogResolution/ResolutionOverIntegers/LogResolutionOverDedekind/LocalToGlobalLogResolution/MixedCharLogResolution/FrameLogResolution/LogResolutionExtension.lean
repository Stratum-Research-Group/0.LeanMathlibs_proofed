import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryWithNoDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension

universe u

set_option maxHeartbeats 1600000 in
theorem exists_logResolution_extending_of_isMonomiallyBounded (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsLogResolutionExtendingOfMonomiallyBounded.{u} p := by
  intro K _ _ _ F hF hπ l I hI hIX s₀ s₁ Vs C hVs hSncVs hπVs hs₁ hCL hO
  have hM : ModelProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  have hP : ValuativePointProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties p
  have : Fact (NormalizationFinite (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) := ⟨Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizationFinite p⟩
  have hX : NormSphereGermAxioms F := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction.normSphereGermAxioms_of_boundaryContainsParameters p F hF.1 (hF.2.2.1 rfl) hF.2.1 hπ
  have htrans := hX.2.2.2.2.1
  obtain ⟨t, htS, htsee⟩ := exists_stableModel_snc_mutually_isMonomiallyBoundedAt p (hF.2.2.1 rfl) hπ s₁ hs₁
  obtain ⟨O, hOo, hCO, hOp⟩ := hO
  have hPS1 : ∀ w ∈ O, IsMonomiallyBoundedAt t s₀.1 w := fun w hw =>
    htrans s₁ t s₀.1 w s₀.2 (htsee w).2 (hOp w hw).2.1
  have hPS2 : ∀ w ∈ O, IsMonomiallyBoundedAt s₀ t.1 w := fun w hw =>
    htrans s₁ s₀ t.1 w t.2 (hOp w hw).2.2 (htsee w).1
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWtV, hWtI, -, -, -, -⟩ := hM.var hWt
  have hW0 : F.IsBlowupModel (normalizedBlowup F.X s₀.1) := ⟨s₀.1, s₀.2, rfl⟩
  obtain ⟨hW0V, -, -, -, -, -⟩ := hM.var hW0
  have hVsS : ∀ R ∈ Vs, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := fun R hR => by
    refine ⟨?_, hπVs R hR⟩
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · exact LogRegularLocus.isSncAt_of_one_mem_pullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) hM hW0 (hVs.1 hR) h1
    · exact (isSncAt_boundaryIdealWithDivisors_fin_zero_iff F.X F.π R).1 (hSncVs R hR h1).1
  have hJmlog : ∀ J : StableModel F, (∀ R ∈ normalizedBlowup F.X J.1, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      IsLogResolutionIdealPrincipalBoundary F (fun i : Fin 0 => i.elim0) I J.1 := fun J hJ =>
    ⟨J.2, fun R hR => ⟨fun _ => ⟨(isSncAt_boundaryIdealWithDivisors_fin_zero_iff F.X F.π R).2 (hJ R hR).1, fun i => i.elim0⟩, (hJ R hR).2,
      fun i => isPrincipalAt_pullback_of_isBlowupModel hM hP (hIX i) ⟨J.1, J.2, rfl⟩ hR⟩⟩
  rcases Set.eq_empty_or_nonempty Vs with hE | hne
  · subst hE
    have hCe : C = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      obtain ⟨-, -, R, hR, -⟩ := (hOp ⟨w, hCL hw⟩ (hCO ⟨w, hCL hw⟩ hw)).1
      exact hR
    refine ⟨t.1, hJmlog t htS, ∅, ∅, ⟨fun R => (R : Set K), ?_, fun R hR => hR.elim, fun R hR => hR.elim, ?_⟩,
      ⟨le_rfl, fun R hR => hR.elim⟩, ⟨Set.empty_subset _, fun R hR => hR.elim⟩,
      ⟨hCL, ∅, @isOpen_empty _ F.topology, by rw [hCe], fun w hw => hw.1.elim⟩⟩
    · intro A _ hA
      obtain ⟨R, hR⟩ := ReductionToBase.BaseDomination.spec_nonempty A
      exact (hA hR).elim
    · ext R
      simp only [Set.mem_empty_iff_false, false_iff]
      rintro ⟨R', hR', -⟩
      exact hR'
  · obtain ⟨Vst, hVst, hcomm, hcen⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction.existsSncBlowupsCenteringDominatedPoints_powerSeriesBaseRing p K 0 F (hF.2.2.1 rfl) 1 ![t.1, s₀.1] ![normalizedBlowup F.X t.1, Vs]
      (fun l => by
        fin_cases l
        · exact ⟨t.2, isOpenSubspace_self hWtV, ReductionToBase.BaseDomination.nonempty_of_isNormalVariety hWtV, hWtI, htS⟩
        · exact ⟨s₀.2, hVs, hne, NormalizationAtCenters.isCoveredByHomogeneousCharts_zero F.G (fun R hR => hVs.2 R hR), hVsS⟩)
    obtain ⟨mm0, hmm0I, hmm0Inv, hmm0M, hVst0, hVst0S⟩ := hVst 0
    obtain ⟨mm1, hmm1I, -, hmm1M, hVst1, -⟩ := hVst 1
    simp only [Fin.isValue, Matrix.cons_val_zero] at hmm0I hmm0Inv hmm0M hVst0
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hmm1I hmm1M hVst1 hcen
    have hQmm0 : F.IsAdmissibleIdeal (normalizedBlowup F.X t.1) mm0 := ⟨hmm0I, hmm0Inv, isCosupportedIn_of_isMonomialIdealAt hWtV hmm0I hmm0M⟩
    obtain ⟨J, -, -, hJnbl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.exists_stableModel_blowup_of_isAdmissibleIdeal t hQmm0
    have hJS : ∀ R ∈ normalizedBlowup F.X J.1, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := fun R hR =>
      hVst0S R (by rw [hVst0, ← hJnbl]; exact hR)
    have hVsV : IsNormalVariety Vs := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.openSubsetIsVariety p K Vs _ hW0V hVs hne
    letI : TopologicalSpace (LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) := F.topology
    obtain ⟨O', hO'o, hO'eq⟩ := isOpen_induced_iff.1 hOo
    refine ⟨J.1, hJmlog J hJS, Vst 1, Vst 0 ∩ Vst 1,
      ⟨mm1, hmm1I, fun R hR => (isMonomialAt_fin_zero_iff F.X F.π mm1 R).2 (hmm1M R hR), isCosupportedIn_of_isMonomialIdealAt hVsV hmm1I hmm1M,
        hVst1⟩, (hcomm 1).2.1, by rw [hJnbl, ← hVst0]; exact (hcomm 1).1, hCL, O', hO'o, fun w hw => ?_,
        fun w hw => ?_⟩
    · have h := hCO ⟨w, hCL hw⟩ hw
      rw [← hO'eq] at h
      exact h
    · have hw' : (⟨w, hw.2⟩ : NormSphere F) ∈ O := by rw [← hO'eq]; exact hw.1
      have hT := (hOp _ hw').1
      have hp1 := hPS1 _ hw'
      have hp2 := hPS2 _ hw'
      obtain ⟨R1, hR1, hc1, -⟩ := hp1
      obtain ⟨R, hR, hc⟩ := hcen 1 w hw.2 ⟨hT.1, hT.2.1, R1, hR1.1, hc1⟩ hT
        ((TorsorLogResolution.MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials _ _ _).1 (hPS1 _ hw')) ((TorsorLogResolution.MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials _ _ _).1 hp2)
      exact ⟨hT.1, hT.2.1, R, hR, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
