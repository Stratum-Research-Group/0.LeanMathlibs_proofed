import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.LocalizationBoundaryIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ModelLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.UnitIdealBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
universe u

theorem localizationPreservesStructure {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk)
    (hN : NormalizedBlowupProperties vk) (hT : BallFamilies.TorusPresentationProperties vk) (hSt : StrictlyStablePropertiesCoherentRadicalClosure vk) (hLF : CubeTowers.LocalizationProperties vk) : LocalizationPreservesStructure vk := by
  intro A J F' c' pp hL
  obtain ⟨-, -, -, hpull, hcod, hst, -⟩ := hLF A J F' c' hL
  have hop : F'.X ⊆ normalizedBlowup A.variety J := hL.op.1
  have hJ : IsCoherentIdealSheaf A.variety J := hL.st.1.1
  have hSt2 : ∀ I, A.IsStableIdeal I → (withFrame A F' c' pp).IsStableIdeal (pullback A.variety I) :=
    fun I hI' => (hst I hI'.1).2.1 hI'
  have hn : (withFrame A F' c' pp).degreeZeroTrdeg = A.degreeZeroTrdeg := by
    show F'.G.degreeZeroTrdeg.toNat = A.F.G.degreeZeroTrdeg.toNat
    rw [hL.G_eq]
  have hrk : (withFrame A F' c' pp).rank = A.rank := by
    show F'.G.rank = A.F.G.rank
    rw [hL.G_eq]
  refine ⟨fun m s hm hs => ⟨fun w hw => hcod m hm w hw, ?_⟩, hSt2, ?_,
    fun R hR => hL.π_eq R hR, ?_, ?_, ?_⟩
  · intro B hB'
    apply hs B
    rw [hn, hrk] at hB'
    exact hB'
  · intro I hI'
    refine ⟨hSt2 I hI'.1, fun R hR => ?_⟩
    obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
    obtain ⟨g, hg⟩ := hI'.2 R₁ hR₁
    exact ⟨g, by rw [hI.pull_at A.F.var hR₁ hRl hd, hg, span_span_of_le hd.1]⟩
  · intro I' R hR _
    obtain ⟨hRl, z, hz, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
    exact (hpull R hRl ⟨z, hz, hd⟩).1
  · intro ξ hξ hξ' hs
    refine (hSt (withFrame A F' c' pp)).2.2.2.2.2.2.1 ξ hξ' fun p hp => ?_
    rcases hp with rfl | ⟨m', hm', hp⟩
    · have h1 : IsTorusPresentation A.F.G c'.tor := hL.G_eq ▸ c'.isTor
      have htor : c'.tor = A.c.tor := hT.congr h1 A.c.isTor
      rw [htor, ← closureIdeal_self]
      exact hs ξ hξ A.c.tor (Or.inl rfl)
    · obtain ⟨m, hm, hmm⟩ := forall₂_exists_of_mem_right hL.lifts m' hm'
      rw [← closureIdeal_self]
      exact hs ξ hξ p (Or.inr ⟨m, hm, hmm ξ hξ' ▸ hp⟩)
  · intro N E φ hPS hiso
    have hφ : IsCoherentIdealSheaf A.variety φ := hPS.phi.1.1
    have hE : ∀ l, IsCoherentIdealSheaf A.variety (E l) := fun l => (hPS.st l).1.1
    have hbk : ∀ {R}, R ∈ F'.X → (1 : A.K) ∈ pullback A.variety φ R → R ∈ A.variety ∧ (1 : A.K) ∈ φ R :=
      fun hR h1 => mem_variety_and_one_mem_of_one_mem_pullback hB hV hI hN A hop hJ hφ hiso hR h1
    refine ⟨⟨hSt2 φ hPS.phi, fun l => hSt2 _ (hPS.st l), fun R hR h1 => ?_⟩,
      fun R hR => ⟨fun h1 => hbk hR h1, fun h => one_mem_pullback_of_one_mem hI A hφ h.1 h.2⟩, fun ξ r => ⟨?_, ?_⟩⟩
    · obtain ⟨hRX, h1'⟩ := hbk hR h1
      obtain ⟨C, α, hC, hEα, hEl⟩ := hPS.loc R hRX h1'
      change ∃ (C : LogCoordinates R (F'.π R)) (α : Fin C.r ↪ Fin N), IsSemistableCoordinates C ∧
        (∀ i, pullback A.variety (E (α i)) R = span R {(C.e i : A.K)}) ∧
        ∀ l, l ∉ Set.range α → (1 : A.K) ∈ pullback A.variety (E l) R
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hR hRX]
      exact ⟨C, α, hC, fun i => by rw [hI.pull_self A.F.var (hE _) hRX]; exact hEα i,
        fun l hl => one_mem_pullback_of_one_mem hI A (hE l) hRX (hEl l hl)⟩
    · rintro ⟨hξ, h1, hC⟩
      obtain ⟨hξX, h1'⟩ := hbk hξ h1
      refine ⟨hξ, hξX, h1', ?_⟩
      change ∃ C : LogCoordinates ξ (F'.π ξ), IsSemistableCoordinates C ∧ C.c = 0 ∧ C.r = r at hC
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hξ hξX] at hC
      exact hC
    · rintro ⟨hξF, hξX, h1, hC⟩
      refine ⟨hξF, one_mem_pullback_of_one_mem hI A hφ hξX h1, ?_⟩
      change ∃ C : LogCoordinates ξ (F'.π ξ), IsSemistableCoordinates C ∧ C.c = 0 ∧ C.r = r
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hξF hξX]
      exact hC

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
