import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PrincipalizationUpToOrder
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
namespace PointwisePrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem maxTaylorCoeffNorm_eq_supNormOnBall_of_le (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a I : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) (hI : A.IsStableIdeal I) {ν₀ ν : ℕ}
    (hle : ν₀ ≤ ν) (h0 : ∀ w ∈ A.F.tube A.F.X, HasLogCoordinatesAtCenter A.F s w → maxTaylorCoeffNorm A.F s I ν₀ w = supNormOnBall A.F s I 1 w) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (hsa : A.BoundsIdealAt s a w) : maxTaylorCoeffNorm A.F s I ν w = supNormOnBall A.F s I 1 w := by
  have hg := hasLogCoordinatesAtCenter_of_boundsIdealAt C hs ha hw hsa
  obtain ⟨-, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw
  obtain ⟨-, -, hmono, hle1, -⟩ := hG hg
  exact le_antisymm (hle1 ν) ((h0 w hw hg).symm.le.trans (hmono hle))

theorem patchingForFamilies_of_forall_order (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) (hP : ∀ ν, A.HasPointwisePrincipalizationUpToOrder ν) : A.PatchingForFamilies := by
  intro n K₀ K a b I s₀ s x' x ha hb hI hs₀ hs hxx hK₀ hK hN₀ hN hKx
  dsimp only
  obtain ⟨ν₀, hν₀⟩ := C.bound A.K A.j A.F s₀ I hs₀.1 hI.1
  choose νs hνs using fun l => C.bound A.K A.j A.F (s l) I (hs l).1 hI.1
  have hle0 : ν₀ ≤ max ν₀ (Finset.univ.sup νs) := le_max_left _ _
  have hlel : ∀ l, νs l ≤ max ν₀ (Finset.univ.sup νs) := fun l =>
    (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _)
  obtain ⟨t₀, t, ht₀, ht, hPT⟩ :=
    hP (max ν₀ (Finset.univ.sup νs)) n a b I s₀ s ((x' + x) / 2) x ha hb hI hs₀ hs (by linarith)
  have hK' : ∀ l, ∀ w ∈ K l, ∃ M, @IsOpen _ A.F.normTopology M ∧ w ∈ M ∧ ∀ w' ∈ M ∩ A.F.normalizedTube,
      (A.BoundsIdealAt (t l) I w' ∧ A.BoundsIdealAt (t l) (s l) w' ∧ (A.BoundsIdealAt (s l) I w' → A.BoundsIdealAt (s l) (t l) w')) ∧
      (A.logNorm a w' - A.logNorm b w' ≤ (x' + x) / 2 → A.EquivalentAt (t l) t₀ w') := by
    intro l w hw
    obtain ⟨N₁, hN₁o, hwN₁, hN₁P⟩ := hN l w hw
    have hE : ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ A.F.normalizedTube,
        A.logNorm a w' - A.logNorm b w' ≤ x → A.EquivalentAt (s l) s₀ w' := by
      by_cases hp : A.logNorm a w - A.logNorm b w ≤ x
      · obtain ⟨N, hNo, hwN, hNP⟩ := (hKx l w hw hp).2
        exact ⟨N, hNo, hwN, fun w' h _ => hNP w' h⟩
      · obtain ⟨N, hNo, hwN, hNP⟩ := exists_isOpen_logNorm_sub_mem L ha hb (hK l hw).1 isOpen_Ioi
          (show _ ∈ Set.Ioi x from lt_of_not_ge hp)
        exact ⟨N, hNo, hwN, fun w' h h' => absurd (hNP w' h.1) (not_lt.2 h')⟩
    obtain ⟨N₂, hN₂o, hwN₂, hN₂P⟩ := hE
    refine ⟨N₁ ∩ N₂, @IsOpen.inter _ A.F.normTopology _ _ hN₁o hN₂o, ⟨hwN₁, hwN₂⟩, fun w' h => ?_⟩
    have h1 := hN₁P w' ⟨h.1.1, h.2⟩
    exact (hPT w' h.2).2 l ⟨h1.1, h1.2, maxTaylorCoeffNorm_eq_supNormOnBall_of_le C (hs l) ha hI (hlel l) (hνs l) h.2.1 h1.1⟩
      (hN₂P w' ⟨h.1.2, h.2⟩)
  refine ⟨t₀, t, ⟨ht₀, fun w hw => ?_⟩, fun l => ⟨⟨ht l, fun w hw => ?_⟩, fun w hw hle => ?_⟩⟩
  · obtain ⟨N, hNo, hwN, hNP⟩ := hN₀ w hw
    have hout : ∀ w' ∈ N ∩ A.F.normalizedTube, A.BoundsIdealAt t₀ I w' ∧ A.BoundsIdealAt t₀ s₀ w' ∧ (A.BoundsIdealAt s₀ I w' → A.BoundsIdealAt s₀ t₀ w') :=
      fun w' hw' => (hPT w' hw'.2).1
        ⟨(hNP w' hw').1, (hNP w' hw').2, maxTaylorCoeffNorm_eq_supNormOnBall_of_le C hs₀ ha hI hle0 hν₀ hw'.2.1 (hNP w' hw').1⟩
    refine ⟨⟨N, hNo, hwN, fun w' h => (hout w' h).1⟩, ⟨N, hNo, hwN, fun w' h => (hout w' h).2.1⟩, ?_⟩
    rintro ⟨N', hN'o, hwN', hN'P⟩
    exact ⟨N ∩ N', @IsOpen.inter _ A.F.normTopology _ _ hNo hN'o, ⟨hwN, hwN'⟩,
      fun w' h => (hout w' ⟨h.1.1, h.2⟩).2.2 (hN'P w' ⟨h.1.2, h.2⟩)⟩
  · obtain ⟨M, hMo, hwM, hMP⟩ := hK' l w hw
    refine ⟨⟨M, hMo, hwM, fun w' h => (hMP w' h).1.1⟩, ⟨M, hMo, hwM, fun w' h => (hMP w' h).1.2.1⟩, ?_⟩
    rintro ⟨N', hN'o, hwN', hN'P⟩
    exact ⟨M ∩ N', @IsOpen.inter _ A.F.normTopology _ _ hMo hN'o, ⟨hwM, hwN'⟩,
      fun w' h => (hMP w' ⟨h.1.1, h.2⟩).1.2.2 (hN'P w' ⟨h.1.2, h.2⟩)⟩
  · obtain ⟨M, hMo, hwM, hMP⟩ := hK' l w hw
    obtain ⟨N, hNo, hwN, hNP⟩ := exists_isOpen_logNorm_sub_mem L ha hb (hK l hw).1 isOpen_Iio
      (show _ ∈ Set.Iio ((x' + x) / 2) by simp only [Set.mem_Iio]; linarith)
    exact ⟨M ∩ N, @IsOpen.inter _ A.F.normTopology _ _ hMo hNo, ⟨hwM, hwN⟩,
      fun w' h => (hMP w' ⟨h.1.1, h.2⟩).2 (le_of_lt (hNP w' h.1.2))⟩

end PointwisePrincipalization

universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem patchingForFamiliesOfCodim_of_succOfLower (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h : HasPointwisePrincipalizationSuccOfLower vk) : PatchingForFamiliesOfCodim vk :=
  fun A m hc hL => PointwisePrincipalization.patchingForFamilies_of_forall_order L C A fun ν => PointwisePrincipalization.hasPointwisePrincipalizationUpToOrder_of_codimLE C Fm h ν A m hc hL

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
