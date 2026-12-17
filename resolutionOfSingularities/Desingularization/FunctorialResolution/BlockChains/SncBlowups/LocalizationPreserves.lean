import Desingularization.SemistableReduction.SncBlowups.LocalizationPreserves
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.FrameLocalizationBoundary
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.InvariantOpenClosureStable
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ModelAsFrame
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.localizationPreserves {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hN : NormalizedBlowupChartDescription k) (hT : BallFamilies.HasTorusPresentations k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k := by
  intro A J F' c' pp hL
  obtain ⟨-, -, -, hpull, hcod, hst, -⟩ := hLF A J F' c' hL
  have hop : F'.X ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space J := hL.op.1
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J := hL.st.1.1
  have hSt2 : ∀ I, A.IsStable I → (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp).IsStable (Desingularization.LogRegularModels.pullback A.space I) :=
    fun I hI' => (hst I hI'.1).2.1 hI'
  have hn : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp).effectiveDim = A.effectiveDim := by
    show F'.G.effectiveDim.toNat = A.F.G.effectiveDim.toNat
    rw [hL.G_eq]
  have hrk : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp).rank = A.rank := by
    show F'.G.torusRank = A.F.G.torusRank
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
    exact ⟨g, by rw [hI.pull_at A.F.var hR₁ hRl hd, hg, spanIn_spanIn_of_le hd.1]⟩
  · intro I' R hR _
    obtain ⟨hRl, z, hz, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
    exact (hpull R hRl ⟨z, hz, hd⟩).1
  · intro ξ hξ hξ' hs
    refine (hSt (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F' c' pp)).2.2.2.2.2.2.1 ξ hξ' fun p hp => ?_
    rcases hp with rfl | ⟨m', hm', hp⟩
    · have h1 : IsTorusPresentation A.F.G c'.tor := hL.G_eq ▸ c'.isTor
      have htor : c'.tor = A.c.tor := hT.congr h1 A.c.isTor
      rw [htor, ← closureIdeal_self]
      exact hs ξ hξ A.c.tor (Or.inl rfl)
    · obtain ⟨m, hm, hmm⟩ := exists_mem_of_forall₂_of_mem_right hL.lifts m' hm'
      rw [← closureIdeal_self]
      exact hs ξ hξ p (Or.inr ⟨m, hm, hmm ξ hξ' ▸ hp⟩)
  · intro N E φ hPS hiso
    have hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hPS.phi.1.1
    have hE : ∀ l, Desingularization.LogRegularModels.IsCoherentIdeal A.space (E l) := fun l => (hPS.st l).1.1
    have hbk : ∀ {R}, R ∈ F'.X → (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space φ R → R ∈ A.space ∧ (1 : A.K) ∈ φ R :=
      fun hR h1 => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.mem_and_one_mem_of_one_mem_pullback hB hV hI hN A hop hJ hφ hiso hR h1
    refine ⟨⟨hSt2 φ hPS.phi, fun l => hSt2 _ (hPS.st l), fun R hR h1 => ?_⟩,
      fun R hR => ⟨fun h1 => hbk hR h1, fun h => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.one_mem_pullback_of_one_mem hI A hφ h.1 h.2⟩, fun ξ r => ⟨?_, ?_⟩⟩
    · obtain ⟨hRX, h1'⟩ := hbk hR h1
      obtain ⟨C, α, hC, hEα, hEl⟩ := hPS.loc R hRX h1'
      change ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (F'.π R)) (α : Fin C.r ↪ Fin N), IsSncLogCoord C ∧
        (∀ i, Desingularization.LogRegularModels.pullback A.space (E (α i)) R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)}) ∧
        ∀ l, l ∉ Set.range α → (1 : A.K) ∈ Desingularization.LogRegularModels.pullback A.space (E l) R
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.boundaryIdeal_eq_of_isFrameLocalization hI A hL hR hRX]
      exact ⟨C, α, hC, fun i => by rw [hI.pull_self A.F.var (hE _) hRX]; exact hEα i,
        fun l hl => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.one_mem_pullback_of_one_mem hI A (hE l) hRX (hEl l hl)⟩
    · rintro ⟨hξ, h1, hC⟩
      obtain ⟨hξX, h1'⟩ := hbk hξ h1
      refine ⟨hξ, hξX, h1', ?_⟩
      change ∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (F'.π ξ), IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r at hC
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.boundaryIdeal_eq_of_isFrameLocalization hI A hL hξ hξX] at hC
      exact hC
    · rintro ⟨hξF, hξX, h1, hC⟩
      refine ⟨hξF, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.one_mem_pullback_of_one_mem hI A hφ hξX h1, ?_⟩
      change ∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (F'.π ξ), IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r
      rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves.boundaryIdeal_eq_of_isFrameLocalization hI A hL hξF hξX]
      exact hC

end Desingularization.SemistableReduction.SingularLocusIdeals
