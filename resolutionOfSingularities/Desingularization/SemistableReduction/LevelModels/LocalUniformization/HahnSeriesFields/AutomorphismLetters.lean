import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselizationHenselianFunction
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isAdmissibleBase_of_isLargeExtension (hB : IsLargeExtension k Ω) : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground

theorem mem_henselization_self [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω))
    (L : IntermediateField k Ω) {f : Ω} (hf : f ∈ L) : f ∈ henselization (normValuation Ω) L :=
  (HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw L).2.1 hf

theorem norm_apply_of_isIsometricPoint {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsIsometricPoint (restrictValuation (normValuation Ω) L) P) (z : L) :
    ‖P z‖ = ‖(z : Ω)‖ := by
  have h : ‖P z‖₊ = ‖(z : Ω)‖₊ := hP z
  have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simpa using h2

open Classical in
noncomputable def automorphismAct (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (P : L →ₐ[k] Ω) : L →ₐ[k] Ω :=
  if h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f then
    (((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (g : Ω →ₐ[k] Ω)).comp L.val else P

theorem automorphismAct_eq (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (hg : ∀ f : L, g f ∈ henselization (normValuation Ω) L)
    (P : L →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : L, j f = P f) (f : L) :
    automorphismAct L g P f = j (g f) := by
  have h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f := ⟨j, hj, hjP⟩
  have hs := Classical.choose_spec h
  have e : automorphismAct L g P f = (Classical.choose h) (g f) := by
    rw [automorphismAct, dif_pos h]; rfl
  rw [e]
  exact algHom_eq_on_henselization_of_eq_on L ((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) (j : Ω →ₐ[k] Ω) hs.1 hj
    (fun z hz => by
      change (Classical.choose h) z = j z
      rw [hs.2 ⟨z, hz⟩, hjP ⟨z, hz⟩]) (g f) (hg f)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
universe u

theorem familyActsByLetters (k Ω : Type u) [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : ValuationAtlases.FamilyActsByLetters k Ω := by
  intro hB K N a hK Φ e b
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have htr := trdeg_adjoinParams_lt_countable_cardinal K a hK
  set gb : Ω ≃ₐ[k] Ω := if b then Φ.g else Φ.g.symm with hgb
  have hiso : ∀ z, ‖gb z‖ = ‖z‖ := by
    cases b
    · intro z
      change ‖Φ.g.symm z‖ = ‖z‖
      rw [← Φ.iso (Φ.g.symm z), AlgEquiv.apply_symm_apply]
    · exact Φ.iso
  have hmem : ∀ f : adjoinParams K a, gb f ∈ henselization (normValuation Ω) (adjoinParams K a) := by
    intro f
    have hf := mem_henselization_self hw (adjoinParams K a) f.2
    cases b
    · change Φ.g.symm f ∈ _
      rw [← Φ.hens_eq] at hf
      obtain ⟨x, hx, hxf⟩ := hf
      rw [← hxf, AlgEquiv.symm_apply_apply]; exact hx
    · change Φ.g f ∈ _
      rw [← Φ.hens_eq]; exact Set.mem_image_of_mem _ hf
  refine ⟨⟨fun P _ => automorphismAct (adjoinParams K a) gb P, fun f hf0 => ?_⟩,
    fun P s j hj hjP f => automorphismAct_eq (adjoinParams K a) gb hmem P j hj hjP f⟩
  have hf0' : (f : Ω) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hx1 : ‖gb f / (f : Ω)‖ = 1 := by
    rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 hf0')]
  obtain ⟨c, hc, g, hg, hval⟩ := exists_isHenselianFunctionWithResidue_of_mem_henselization hw (adjoinParams K a) e (hmem f) f.2 hx1
  refine ⟨c, hc, g, hg, fun P s hP hs => ?_⟩
  obtain ⟨j, hj, hjP⟩ := hB.ext (adjoinParams K a) htr P (norm_apply_of_isIsometricPoint hP)
  change automorphismAct (adjoinParams K a) gb P f = _
  rw [automorphismAct_eq (adjoinParams K a) gb hmem P j hj hjP f, hval P hP s hs (j : Ω →ₐ[k] Ω) hj hjP]
  have hPf : P f ≠ 0 := by
    intro h; rw [← hjP] at h; exact hf0' ((map_eq_zero_iff _ j.injective).1 h)
  change j (gb f) = P f * j (gb f / f)
  rw [map_div₀, hjP, mul_div_cancel₀ _ hPf]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
