import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem negLogIdealNorm_eq_of_subset_of_centre {W V V' : Model k K} (hW : IsNormalVariety W) (hVW : V ⊆ W) (hsub : V' ⊆ V) (J : IdealSheaf k K)
    {w : SeminormPoint k K} {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V') (hc₀ : w.HasCenter R₀) : negLogIdealNorm V' J w = negLogIdealNorm V J w := by
  unfold negLogIdealNorm idealNorm
  congr 3
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hsub hR, hc, f, hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    have hRR : R = R₀ := (ChartProperties.valuationPointAxioms k).cen_uniq hW (hVW hR) (hVW (hsub hR₀)) hc hc₀
    subst hRR
    exact ⟨R, hR₀, hc, f, hf, rfl⟩

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem finalStageExists_of_frameReducedIdealIsIdeal_tauBlowupCompatible (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) (hβI : FrameReducedIdealIsIdeal.{u})
    (h3 : TauBlowupCompatible K F X π RC) : FinalStageExists K F X π RC RL := by
  intro hS ff G
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨-, ⟨-, hpre, -, -⟩, -, ⟨W'', hB'', hYo⟩, -⟩ := h3 hS ff G.blowupChoice
  obtain ⟨hiI, hiC, -, -⟩ := G.blowupIdeal_spec
  obtain ⟨⟨-, -, -, -, M, hM⟩, -⟩ := normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ W'' G.blowupChoice.tauBlowup hB'' hYo G.blowupIdeal hiI hiC
  have hW''v : IsNormalVariety W'' := (Seeing.isFrameBlowupModel_isVariety_modif hW hB'').1
  have hsub : G.blowupChoice.second.middlePreimage ⊆ G.blowupChoice.tauBlowup := by
    rw [← hpre]; exact fun R hR => hR.1
  have h6 : (6 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have hN : 0 < (G.blowupChoice.second.first.pψ 6).N := (G.blowupChoice.second.first.seeψ₁ 6 h6).1.1.2.2
  have hCpos : 0 < (G.blowupChoice.second.first.pψ 6).N * (⌈M⌉₊ + 1) := Nat.mul_pos hN (Nat.succ_pos _)
  refine ⟨{ resolution := G, cutConstantSix := (G.blowupChoice.second.first.pψ 6).N * (⌈M⌉₊ + 1), cutConstantSix_pos := hCpos, dvd_cutConstantSix := dvd_mul_right _ _,
            val_le_cutConstantSix := ?_ }, rfl⟩
  intro w hw
  obtain ⟨R₀, hR₀, hc₀⟩ := hw
  have hwY : w ∈ tube ff.model ff.β G.blowupChoice.tauBlowup := ⟨R₀, hsub hR₀, hc₀⟩
  have h1 : ⌈M⌉₊ ≤ (G.blowupChoice.second.first.pψ 6).N * (⌈M⌉₊ + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hN)
  rw [negLogIdealNorm_eq_of_subset_of_centre hW''v hYo.1 hsub G.blowupIdeal hR₀ hc₀]
  calc negLogIdealNorm G.blowupChoice.tauBlowup G.blowupIdeal w.pt ≤ M := hM w hwY
    _ ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    _ ≤ (((G.blowupChoice.second.first.pψ 6).N * (⌈M⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h1

end Foliation.AllRanks.Global.ListedStructures
