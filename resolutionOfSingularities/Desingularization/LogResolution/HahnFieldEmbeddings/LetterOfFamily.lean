import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.PresentedFunctionHenselization
open IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isTrivialOn_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => by
  have := hB.triv c hc
  change ‖algebraMap k Ω c‖₊ = 1
  exact NNReal.eq (by simpa using this)

theorem mem_henselizationOver_of_mem [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (_ : Henselization.IsTrivialOn k Ω (normValuation Ω))
    (L : IntermediateField k Ω) {f : Ω} (hf : f ∈ L) : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

theorem norm_apply_of_isIsometricPoint {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P) (z : L) :
    ‖P z‖ = ‖(z : Ω)‖ := by
  have h : ‖P z‖₊ = ‖(z : Ω)‖₊ := hP z
  have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simpa using h2

open Classical in
noncomputable def isometricExtensionComp (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (P : L →ₐ[k] Ω) : L →ₐ[k] Ω :=
  if h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f then
    (((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (g : Ω →ₐ[k] Ω)).comp L.val else P

theorem isometricExtensionComp_apply (L : IntermediateField k Ω) (g : Ω ≃ₐ[k] Ω) (hg : ∀ f : L, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L)
    (P : L →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : L, j f = P f) (f : L) :
    isometricExtensionComp L g P f = j (g f) := by
  have h : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : L, j f = P f := ⟨j, hj, hjP⟩
  have hs := Classical.choose_spec h
  have e : isometricExtensionComp L g P f = (Classical.choose h) (g f) := by
    rw [isometricExtensionComp, dif_pos h]; rfl
  rw [e]
  exact eq_on_henselizationOver_of_eq_on L ((Classical.choose h : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) (j : Ω →ₐ[k] Ω) hs.1 hj
    (fun z hz => by
      change (Classical.choose h) z = j z
      rw [hs.2 ⟨z, hz⟩, hjP ⟨z, hz⟩]) (g f) (hg f)

end Desingularization.LogResolution.AdditiveWords.GaussExtension

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussExtension
universe u

theorem familyDefinesLetter (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : PushedBall.FamilyDefinesLetter k Ω := by
  intro κg hB K N a hK _ Φ e b
  have hw := isTrivialOn_of_isLargeHahnField hB
  have htr := isSmall_adjoinTuple K a hK.1
  have hV := hK.adjoinTuple hB.triv a
  set gb : Ω ≃ₐ[k] Ω := if b then Φ.g else Φ.g.symm with hgb
  have hiso : ∀ z, ‖gb z‖ = ‖z‖ := by
    cases b
    · intro z
      change ‖Φ.g.symm z‖ = ‖z‖
      rw [← Φ.iso (Φ.g.symm z), AlgEquiv.apply_symm_apply]
    · exact Φ.iso
  have hmem : ∀ f : adjoinTuple K a, gb f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    intro f
    have hf := mem_henselizationOver_of_mem (κg := κg) hw (adjoinTuple K a) f.2
    cases b
    · change Φ.g.symm f ∈ _
      rw [← Φ.hens_eq] at hf
      obtain ⟨x, hx, hxf⟩ := hf
      rw [← hxf, AlgEquiv.symm_apply_apply]; exact hx
    · change Φ.g f ∈ _
      rw [← Φ.hens_eq]; exact Set.mem_image_of_mem _ hf
  have hlk : IsUniformlyNearId κg gb := by
    cases b
    · exact Φ.isUniformlyNearId_toAlgEquiv_symm
    · exact Φ.isUniformlyNearId_toAlgEquiv
  refine ⟨⟨fun P _ => isometricExtensionComp (adjoinTuple K a) gb P, groundComapSubfield κg (adjoinTuple K a),
    ⟨isFFiniteSubfield_groundComapSubfield hV.1.isFFiniteSubfield hV.1.mem_of_mem_ground, fun c hc => (hV.1.norm_le_one _ hc : ‖(c : Ω)‖₊ ≤ 1)⟩, fun P s hP _ => ?_, fun f hf0 => ?_⟩, rfl,
    fun P s j hj hjP f => isometricExtensionComp_apply (adjoinTuple K a) gb hmem P j hj hjP f⟩
  · obtain ⟨j, hj, hjP⟩ := hB.ext (adjoinTuple K a) htr P (norm_apply_of_isIsometricPoint hP)
    refine hlk.imp fun ρ h => ⟨h.1, fun c hc => ?_⟩
    rw [isometricExtensionComp_apply (adjoinTuple K a) gb hmem P j hj hjP c, ← hjP, ← map_sub, hj]; exact h.2 _ hc
  have hf0' : (f : Ω) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hx1 : ‖gb f / (f : Ω)‖ = 1 := by
    rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 hf0')]
  obtain ⟨c, hc, g, hg, hval⟩ := exists_isPresentedFunctionWithResidue_of_mem_henselizationOver hV e
    ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).div_mem (hmem f) (RelativeHenselization.mem_henselizationOver_of_mem f.2)) hx1
  refine ⟨c, hc, g, hg, fun P s hP hs => ?_⟩
  obtain ⟨j, hj, hjP⟩ := hB.ext (adjoinTuple K a) htr P (norm_apply_of_isIsometricPoint hP)
  change isometricExtensionComp (adjoinTuple K a) gb P f = _
  rw [isometricExtensionComp_apply (adjoinTuple K a) gb hmem P j hj hjP f, hval P s (j : Ω →+* Ω) hj hjP]
  have hPf : P f ≠ 0 := by
    intro h; rw [← hjP] at h; exact hf0' ((map_eq_zero_iff _ j.injective).1 h)
  change j (gb f) = P f * j (gb f / f)
  rw [map_div₀, hjP, mul_div_cancel₀ _ hPf]

end Desingularization.LogResolution.AdditiveWords
