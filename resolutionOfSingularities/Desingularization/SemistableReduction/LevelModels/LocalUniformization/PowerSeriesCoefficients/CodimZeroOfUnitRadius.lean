import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimZeroOfLogSubmersive
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveCodimZero
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimZeroOfUnitRadius_of_rankConditionImpliesCodimLE (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (hIcl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hTermMemMonomialsAndNonUnitIff : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk)
    (hCh : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtension : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution vk)
    (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StabilityProperties vk) (hRC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.RankConditionImpliesCodimLE vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimZeroOfUnitRadius vk := by
  intro K _ _ j F W V c hW hVW hInv w hw z hz hwz hex
  obtain ⟨m, hm, p, hp, hpT⟩ := hex
  obtain ⟨hWvar, -, -, hQ, -, -⟩ := hM.var hW
  have hVvar : IsSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨z, hz⟩
  have hzW : z ∈ W := hVW.1 hz
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWvar hR⟩
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVW.2⟩
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hπT⟩ := hI.at_pt hWW hQ.1 hzW
  have hnz : ∃ f ∈ pullback F.X F.π z, f ≠ 0 := ⟨f0, by rw [hπT]; exact Submodule.subset_span hf0T, hf0⟩
  have hpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.pt hWvar hzW
    exact ⟨A, hA, hzA⟩
  have hmem : IsMember c z p := Or.inr ⟨m, hm, hp⟩
  obtain ⟨l, hl, hpl⟩ := hCh.word_with c hVvar hz hmem
  have hlet := hCh.word_ok c hz hl
  have hkeepP : ∀ q ∈ l, MapsCoeffsInto q.τ (z : Set K) := fun q hq => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hz (hlet.1 q hq)).1
  have hkeep : MapsCoeffsInto (expansionOfList l).τ (z : Set K) := hSA.word_keeps l z.zero_mem hkeepP
  have hpi := hCh.pi c hW hVW hInv
  have hsc : ∀ m ∈ monomials (pullback F.X F.π) z, ScalesByUnit (z : Set K) (expansionOfList l).τ m := fun m hm =>
    hSA.word_scales l hkeepP (fun q hq => (hpi.2 z hz q (hlet.1 q hq)).2 m hm)
  have hsub : LogSubmersive (pullback F.X F.π) z (expansionOfList l) :=
    logSubmersive_expansionOfList_of_mem_pair _ z l c.tor p hlet.2.2.1 hpl (c.unit m hm z hz p hp hpT)
  refine ⟨hRC K j F W V c V hW hVW hInv (Or.inl rfl) w hw z hz hwz 0
    (codimLEAt_zero_of_logSubmersive hB hSA hPowerSeriesExtension hTermMemMonomialsAndNonUnitIff c z l hl hpt hπz hkeep hsc hsub), ?_⟩
  intro I hIst
  obtain ⟨⟨hIidl, hIinv, -⟩, hIm⟩ := hIst
  have hInvI : IsStable c V I := ⟨hIidl, hIinv, hIm⟩
  have hEqv : IsEquivariant c V := fun R hR q hq => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR hq).1
  obtain ⟨hS, -⟩ := hStabilityProperties.icl_rad c hVvar hInv hEqv hInvI
  have hkI : ∀ q ∈ l, MapsCoeffsInto q.τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z)) := fun q hq => hS.2 z hz q (hlet.1 q hq)
  have h0 : (0 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z) := hIcl.span.2.2.1 (Submodule.zero_mem _)
  have hkw : MapsCoeffsInto (expansionOfList l).τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z)) := hSA.word_keeps l h0 hkI
  obtain ⟨L0, -, -⟩ := id hsub
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP K (pullback F.X F.π) z hpt L0).1 1
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom l
  have hτe : (⇑τ) = (expansionOfList l).τ := funext hτ
  have hπrad : pullback F.X F.π z ⊆ radical z (pullback F.X F.π z) := fun f hf =>
    ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hkrad : ∀ q ∈ l, MapsCoeffsInto q.τ (radical z (pullback F.X F.π z)) := fun q hq =>
    hK.krad q.τ (hkeepP q hq) hπz (hpi.2 z hz q (hlet.1 q hq)).1
  have h0r : (0 : K) ∈ radical z (pullback F.X F.π z) := ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hwr : MapsCoeffsInto (expansionOfList l).τ (radical z (pullback F.X F.π z)) := hSA.word_keeps l h0r hkrad
  have hτlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [hτe]; exact GaussNorms.mapsFieldOfDefinitionToPowerSeries_expansionOfList hCh c hz hl
  obtain ⟨-, -, hT⟩ := hST (pullback F.X F.π) z L0 τ₀ hpt hπz hnz hτ₀m hτ₀T (expansionOfList l) τ hτ hτm hτlev
    (by rw [hτe]; exact hkeep) (fun f hf => by rw [hτe]; exact hwr f (hπrad hf))
  have hIz : I z ⊆ z := (hI.at_pt hVV hIidl hz).1
  have hsubz : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z) ⊆ z := fun f hf => (hIcl.sub (hB.pt hpt).2.1 hIz hf).1
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z) = span z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z) ∩ monomials (pullback F.X F.π) z)
  exact (hT hsub).2 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (I z)) hsubz hIcl.span.1 (by rw [hτe]; exact hkw)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
