import Foliation.AllRanks.Global.ListedStructures.CutOpenSubset
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem firstGluingStage_isOpenIn_upperRegion_nbl (h9 : OffBBookkeeping K F X π) (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : FirstGluingStage ff) :
    IsOpenSubspace G.upperRegion (normalizedBlowup ff.model G.ideal₁) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  obtain ⟨-, hW₁, hO₁, hV₁W, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G
  have h9' := h9 hS ff G
  have oχ : IsOpenSubspace G.chiNonneg₁ (normalizedBlowup ff.model G.ideal₁) := GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W G.seeχ₁.1
  have o5 : IsOpenSubspace (G.psiGe₁ 5) (normalizedBlowup ff.model G.ideal₁) :=
    GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W (G.seeψ₁ 5 (five_mem_thresholdLevels)).1
  have oc : IsOpenSubspace G.overBOrCommon₁ (normalizedBlowup ff.model G.ideal₁) := ⟨h9'.2.1.1.trans oχ.1, h9'.2.1.2⟩
  have hY : G.upperRegion = (G.chiNonneg₁ ∩ G.psiGe₁ 5) ∩ G.overBOrCommon₁ := by
    ext R; simp only [FirstGluingStage.upperRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hY]; exact (ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter oχ o5) oc

theorem blowupChoiceExists_of_upperPreimageIsBlowup_pushforwardIdealsExist (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h15 : UpperPreimageIsBlowup K F X π RC) (h3i : PushforwardIdealsExist K F X π RC) : BlowupChoiceExists K F X π RC := by
  intro hS ff G
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨-, -, -, -, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS G.first
  obtain ⟨c, hcI, hcC, hcY⟩ := h15 hS ff G
  obtain ⟨d₀, hd⟩ := h3i hS ff G c hcI hcC hcY
  have hdd : PushforwardIdealsGood G c (max d₀ 1) := hd _ (le_max_left _ _)
  obtain ⟨-, -, -, -, M₀, hM₀⟩ :=
    (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' (normalizedBlowup ff.model G.first.ideal₁) G.first.upperRegion hBM oY c hcI hcC).1
  have hMl : ∀ l, ∃ M : ℝ, ∀ w ∈ tube ff.model ff.β G.first.upperRegion, negLogIdealNorm G.first.upperRegion (pushforwardIdeal G c (max d₀ 1) l) w.pt ≤ M := by
    intro l
    obtain ⟨-, -, -, -, M, hM⟩ := (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' (normalizedBlowup ff.model G.first.ideal₁) G.first.upperRegion hBM oY
      (pushforwardIdeal G c (max d₀ 1) l) (hdd l).1 (hdd l).2.1).1
    exact ⟨M, hM⟩
  choose Mf hMf using hMl
  set B : ℝ := |M₀| + ∑ l, |Mf l| with hB
  have hsum : ∀ l, |Mf l| ≤ ∑ l', |Mf l'| := fun l =>
    Finset.single_le_sum (f := fun l' => |Mf l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  have hN : 0 < (G.first.pψ 9).N := (G.first.seeψ₁ 9 nine_mem_thresholdLevels).1.1.2.2
  set Cb : ℕ := (G.first.pψ 9).N * (⌈B⌉₊ + 1) with hCb
  have hCbB : B < (Cb : ℝ) := by
    have h1 : B < (⌈B⌉₊ : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil B) (by linarith)
    have h2 : ((⌈B⌉₊ : ℝ) + 1) ≤ (Cb : ℝ) := by
      rw [hCb]; push_cast
      have : (1 : ℝ) ≤ ((G.first.pψ 9).N : ℝ) := by exact_mod_cast hN
      nlinarith [Nat.cast_nonneg (α := ℝ) ⌈B⌉₊]
    linarith
  have hB0 : 0 ≤ ∑ l, |Mf l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨⟨G, c, ⟨hcI, hcC, hcY⟩, max d₀ 1, le_max_right _ _, hdd, Cb, ?_, ?_, ?_⟩, rfl⟩
  · exact Nat.mul_pos hN (Nat.succ_pos _)
  · exact Dvd.intro _ rfl
  · intro w hw
    refine ⟨?_, fun l => ?_⟩
    · have := hM₀ w hw
      have : M₀ ≤ |M₀| := le_abs_self M₀
      linarith
    · have h1 := hMf l w hw
      have h2 : Mf l ≤ |Mf l| := le_abs_self _
      have h3 := hsum l
      have hd1 : (1 : ℝ) ≤ ((max d₀ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d₀ 1
      have hC0 : (0 : ℝ) ≤ (Cb : ℝ) := Nat.cast_nonneg _
      have : (Cb : ℝ) ≤ (Cb : ℝ) * ((max d₀ 1 : ℕ) : ℝ) := le_mul_of_one_le_right hC0 hd1
      have : |Mf l| ≤ B := by rw [hB]; linarith [abs_nonneg M₀]
      linarith

end Foliation.AllRanks.Global.ListedStructures
