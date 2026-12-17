import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianFunctionOfHenselization
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ActionExtension
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isTrivialOnBase_of_largeField (hB : LargeField k Ω) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => by
  have := hB.triv c hc
  change ‖algebraMap k Ω c‖₊ = 1
  exact NNReal.eq (by simpa using this)

theorem mem_henselization_self [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω))
    (L : IntermediateField k Ω) {f : Ω} (hf : f ∈ L) : f ∈ Desingularization.henselization (normValuation Ω) L :=
  (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw L).2.1 hf

theorem norm_apply_of_isPointOverValuation {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsPointOverValuation (Desingularization.restrict (normValuation Ω) L) P) (z : L) :
    ‖P z‖ = ‖(z : Ω)‖ := by
  have h : ‖P z‖₊ = ‖(z : Ω)‖₊ := hP z
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simpa using this

open Classical in
noncomputable def automorphismAct (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (P : L →ₐ[k] Ω) : L →ₐ[k] Ω :=
  if h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f then
    (((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (g : Ω →ₐ[k] Ω)).comp L.val else P

theorem automorphismAct_apply (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (hg : ∀ f : L, g f ∈ Desingularization.henselization (normValuation Ω) L)
    (P : L →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : L, j f = P f) (f : L) :
    automorphismAct L g P f = j (g f) := by
  have h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f := ⟨j, hj, hjP⟩
  have hs := Classical.choose_spec h
  have e : automorphismAct L g P f = (Classical.choose h) (g f) := by
    rw [automorphismAct, dif_pos h]; rfl
  rw [e]
  exact apply_eq_of_mem_henselization L ((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) (j : Ω →ₐ[k] Ω) hs.1 hj
    (fun z hz => by
      change (Classical.choose h) z = j z
      rw [hs.2 ⟨z, hz⟩, hjP ⟨z, hz⟩]) (g f) (hg f)

end Desingularization.SemistableReduction.EquivariantActions.ActionExtension

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ActionExtension
universe u

theorem existsActionOfFamily (k Ω : Type u) [Field k] [Desingularization.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FormalFlows.ExistsActionOfFamily k Ω := by
  intro hB K N a hK Φ e b
  have hw := isTrivialOnBase_of_largeField hB
  have htr := trdeg_adjoinTuple_finite K a hK
  set gb : Ω ≃ₐ[k] Ω := if b then Φ.g else Φ.g.symm with hgb
  have hiso : ∀ z, ‖gb z‖ = ‖z‖ := by
    cases b
    · intro z
      change ‖Φ.g.symm z‖ = ‖z‖
      rw [← Φ.iso (Φ.g.symm z), AlgEquiv.apply_symm_apply]
    · exact Φ.iso
  have hmem : ∀ f : adjoinTuple K a, gb f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
    intro f
    have hf := mem_henselization_self hw (adjoinTuple K a) f.2
    cases b
    · change Φ.g.symm f ∈ _
      rw [← Φ.hens_eq] at hf
      obtain ⟨x, hx, hxf⟩ := hf
      rw [← hxf, AlgEquiv.symm_apply_apply]; exact hx
    · change Φ.g f ∈ _
      rw [← Φ.hens_eq]; exact Set.mem_image_of_mem _ hf
  refine ⟨⟨fun P _ => automorphismAct (adjoinTuple K a) gb P, fun f hf0 => ?_⟩,
    fun P s j hj hjP f => automorphismAct_apply (adjoinTuple K a) gb hmem P j hj hjP f⟩
  have hf0' : (f : Ω) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hx1 : ‖gb f / (f : Ω)‖ = 1 := by
    rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 hf0')]
  obtain ⟨c, hc, g, hg, hval⟩ := exists_isHenselianFunctionWithResidue_of_mem_henselization hw (adjoinTuple K a) e (hmem f) f.2 hx1
  refine ⟨c, hc, g, hg, fun P s hP hs => ?_⟩
  obtain ⟨j, hj, hjP⟩ := hB.ext (adjoinTuple K a) htr P (norm_apply_of_isPointOverValuation hP)
  change automorphismAct (adjoinTuple K a) gb P f = _
  rw [automorphismAct_apply (adjoinTuple K a) gb hmem P j hj hjP f, hval P hP s hs (j : Ω →ₐ[k] Ω) hj hjP]
  have hPf : P f ≠ 0 := by
    intro h; rw [← hjP] at h; exact hf0' ((map_eq_zero_iff _ j.injective).1 h)
  change j (gb f) = P f * j (gb f / f)
  rw [map_div₀, hjP, mul_div_cancel₀ _ hPf]

end Desingularization.SemistableReduction.EquivariantActions
