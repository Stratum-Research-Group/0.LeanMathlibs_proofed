import Desingularization.SemistableReduction.LocalDominatingModels.PatchingFamilyFromOrderReduction
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CodimensionInduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
namespace Desingularization.SemistableReduction.Cubes
namespace TaylorNormInduction
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.maxDerivNorm_eq_ballSup_of_le (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) (hI : A.IsStable I) {ν₀ ν : ℕ}
    (hle : ν₀ ≤ ν) (h0 : ∀ w ∈ A.F.tube A.F.X, IsLogRegularAtCenterOnBlowup A.F s w → maxDerivNorm A.F s I ν₀ w = ballSup A.F s I 1 w) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hsa : A.ModelBoundsTaylorNorm s a w) : maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w := by
  have hg := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.isGoodAtCenter_of_modelBoundsTaylorNorm C hs ha hw hsa
  obtain ⟨-, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw
  obtain ⟨-, -, hmono, hle1, -⟩ := hG hg
  exact le_antisymm (hle1 ν) ((h0 w hw hg).symm.le.trans (hmono hle))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.existsPatchingFamily_of_forall_pointwiseOrderReduction (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (hP : ∀ ν, A.PointwiseOrderReduction ν) : A.ExistsPatchingFamily := by
  intro n K₀ K a b I s₀ s x' x ha hb hI hs₀ hs hxx hK₀ hK hN₀ hN hKx
  dsimp only
  obtain ⟨ν₀, hν₀⟩ := C.bound A.K A.j A.F s₀ I hs₀.1 hI.1
  choose νs hνs using fun l => C.bound A.K A.j A.F (s l) I (hs l).1 hI.1
  have hle0 : ν₀ ≤ max ν₀ (Finset.univ.sup νs) := le_max_left _ _
  have hlel : ∀ l, νs l ≤ max ν₀ (Finset.univ.sup νs) := fun l =>
    (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _)
  obtain ⟨t₀, t, ht₀, ht, hPT⟩ :=
    hP (max ν₀ (Finset.univ.sup νs)) n a b I s₀ s ((x' + x) / 2) x ha hb hI hs₀ hs (by linarith)
  have hK' : ∀ l, ∀ w ∈ K l, ∃ M, @IsOpen _ A.F.normTopology M ∧ w ∈ M ∧ ∀ w' ∈ M ∩ A.F.link,
      (A.ModelBoundsTaylorNorm (t l) I w' ∧ A.ModelBoundsTaylorNorm (t l) (s l) w' ∧ (A.ModelBoundsTaylorNorm (s l) I w' → A.ModelBoundsTaylorNorm (s l) (t l) w')) ∧
      (A.logNorm a w' - A.logNorm b w' ≤ (x' + x) / 2 → A.BoundsMutually (t l) t₀ w') := by
    intro l w hw
    obtain ⟨N₁, hN₁o, hwN₁, hN₁P⟩ := hN l w hw
    have hE : ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ A.F.link,
        A.logNorm a w' - A.logNorm b w' ≤ x → A.BoundsMutually (s l) s₀ w' := by
      by_cases hp : A.logNorm a w - A.logNorm b w ≤ x
      · obtain ⟨N, hNo, hwN, hNP⟩ := (hKx l w hw hp).2
        exact ⟨N, hNo, hwN, fun w' h _ => hNP w' h⟩
      · obtain ⟨N, hNo, hwN, hNP⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.eventually_log_sub_mem L ha hb (hK l hw).1 isOpen_Ioi
          (show _ ∈ Set.Ioi x from lt_of_not_ge hp)
        exact ⟨N, hNo, hwN, fun w' h h' => absurd (hNP w' h.1) (not_lt.2 h')⟩
    obtain ⟨N₂, hN₂o, hwN₂, hN₂P⟩ := hE
    refine ⟨N₁ ∩ N₂, @IsOpen.inter _ A.F.normTopology _ _ hN₁o hN₂o, ⟨hwN₁, hwN₂⟩, fun w' h => ?_⟩
    have h1 := hN₁P w' ⟨h.1.1, h.2⟩
    exact (hPT w' h.2).2 l ⟨h1.1, h1.2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.maxDerivNorm_eq_ballSup_of_le C (hs l) ha hI (hlel l) (hνs l) h.2.1 h1.1⟩
      (hN₂P w' ⟨h.1.2, h.2⟩)
  refine ⟨t₀, t, ⟨ht₀, fun w hw => ?_⟩, fun l => ⟨⟨ht l, fun w hw => ?_⟩, fun w hw hle => ?_⟩⟩
  · obtain ⟨N, hNo, hwN, hNP⟩ := hN₀ w hw
    have hout : ∀ w' ∈ N ∩ A.F.link, A.ModelBoundsTaylorNorm t₀ I w' ∧ A.ModelBoundsTaylorNorm t₀ s₀ w' ∧ (A.ModelBoundsTaylorNorm s₀ I w' → A.ModelBoundsTaylorNorm s₀ t₀ w') :=
      fun w' hw' => (hPT w' hw'.2).1
        ⟨(hNP w' hw').1, (hNP w' hw').2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.maxDerivNorm_eq_ballSup_of_le C hs₀ ha hI hle0 hν₀ hw'.2.1 (hNP w' hw').1⟩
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
    obtain ⟨N, hNo, hwN, hNP⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.eventually_log_sub_mem L ha hb (hK l hw).1 isOpen_Iio
      (show _ ∈ Set.Iio ((x' + x) / 2) by simp only [Set.mem_Iio]; linarith)
    exact ⟨M ∩ N, @IsOpen.inter _ A.F.normTopology _ _ hMo hNo, ⟨hwM, hwN⟩,
      fun w' h => (hMP w' ⟨h.1.1, h.2⟩).2 (le_of_lt (hNP w' h.1.2))⟩

end TaylorNormInduction

universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.forall_of_pointwiseOrderReductionInduction (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchingFamilyOfLowerCodim k :=
  fun A m hc hL => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.existsPatchingFamily_of_forall_pointwiseOrderReduction L C A fun ν => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_codim_of_lower C Fm h ν A m hc hL

end Desingularization.SemistableReduction.Cubes
