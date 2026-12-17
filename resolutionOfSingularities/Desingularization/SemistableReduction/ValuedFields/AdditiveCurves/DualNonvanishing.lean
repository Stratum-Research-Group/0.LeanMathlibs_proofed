import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TowerValuationBound
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure in
open Classical in
theorem dual_ne_zero_of_pos [IsAlgClosed Ω] (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) (hIsoUp : IsomorphismLifts k Ω w)
    (hDerExt : DerivationExtends k Ω w) (hDerT : DerivationTranscendental k Ω w) {L : IntermediateField k Ω}
    (G : Finset Ω) (hGL : ∀ g ∈ G, g ∈ L) (hLG : L ≤ adjoin k (G : Set Ω)) (T : Finset L)
    (hsep : ∀ a ∈ L, IsSeparable (adjoin k ((↑) '' (T : Set L) : Set Ω)) a) (x : L) (hx : x ∈ T)
    (C : IntermediateField k Ω) (hC : IsAlgClosed C) (hMC : ∀ y ∈ T, y ≠ x → (y : Ω) ∈ C)
    (hρ : 0 < LocalUniformization.dist w (x : Ω) C) :
    ∃ d : Derivation k L Ω, (∀ y ∈ T, d y = if y = x then 1 else 0) ∧
      ∃ B : ℝ≥0, ∀ a : L, w (d a) ≤ B * w (a : Ω) := by
  set K0 := adjoin k ((↑) '' (T : Set L) : Set Ω)
  set ρ := LocalUniformization.dist w (x : Ω) C
  set Fx := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.henselizationField w (C ⊔ k⟮(x : Ω)⟯)
  obtain ⟨D, hD0, hD1, -, hDb⟩ := hDerT C Fx x hC (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.coe_henselizationField w _) hρ
  have hK0F : K0 ≤ Fx := adjoin_le_iff.2 (by
    rintro _ ⟨y, hy, rfl⟩
    apply Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w
    by_cases hyx : y = x
    · subst hyx; exact (le_sup_right : k⟮(y : Ω)⟯ ≤ _) (mem_adjoin_simple_self k _)
    · exact (le_sup_left : C ≤ _) (hMC y hy hyx))
  set δ := restrictDomain hK0F D
  set E := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.henselizationField w K0
  set N := E ⊔ L
  have hK0E : K0 ≤ E := fun a ha => Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w K0 ha
  have hEN : E ≤ N := le_sup_left
  have hLN : L ≤ N := le_sup_right
  have hK0N : K0 ≤ N := hK0E.trans hEN
  have hsepE : ∀ a ∈ E, IsSeparable K0 a := fun a ha => ((Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.mem_henselization w K0).1 ha).1
  have hsepN : ∀ a ∈ N, IsSeparable K0 a := by
    intro a ha
    have hle : N ≤ (separableClosure K0 Ω).restrictScalars k :=
      sup_le (fun y hy => (mem_separableClosure_iff).2 (hsepE y hy))
        (fun y hy => (mem_separableClosure_iff).2 (hsep y hy))
    exact (mem_separableClosure_iff).1 (hle ha)
  obtain ⟨D', hD'⟩ := (hDerExt K0 N hK0N hsepN).1 δ
  have hbE : ∀ a : E, w (restrictDomain hEN D' a) ≤ ρ⁻¹ * w (a : Ω) := by
    refine (hDerExt K0 E hK0E hsepE).2.2 (fun _ h => h) (restrictDomain hEN D') ρ⁻¹ fun a => ?_
    rw [restrictDerivation_apply]
    have : (⟨((⟨(a : Ω), hK0E a.2⟩ : E) : Ω), hEN (hK0E a.2)⟩ : N) = ⟨a, hK0N a.2⟩ := rfl
    rw [this, hD', restrictDerivation_apply, le_inv_mul_iff₀ hρ, mul_comm]
    exact hDb _
  have hE : HasIsomorphicValueGroup w E := hHIso K0 E rfl
  obtain ⟨B, hB⟩ := valuation_bound_of_tower hIsoUp hE hEN D' ρ⁻¹ (fun a ha => hbE ⟨a, ha⟩) G
    (fun g hg => Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isSeparable_mono hK0E (hsep g (hGL g hg))) (fun g hg => hLN (hGL g hg))
  refine ⟨restrictDomain hLN D', fun y hy => ?_, B, fun a => ?_⟩
  · rw [restrictDerivation_apply]
    have hyK : (y : Ω) ∈ K0 := subset_adjoin k _ ⟨y, hy, rfl⟩
    have : (⟨(y : Ω), hLN y.2⟩ : N) = ⟨((⟨(y : Ω), hyK⟩ : K0) : Ω), hK0N hyK⟩ := rfl
    rw [this, hD', restrictDerivation_apply]
    by_cases hyx : y = x
    · rw [if_pos hyx]; exact hD1 _ (by simp [hyx])
    · rw [if_neg hyx]; exact hD0 _ (hMC y hy hyx)
  · rw [restrictDerivation_apply]
    exact hB a ((le_sup_right : adjoin k (G : Set Ω) ≤ E ⊔ _) (hLG a.2)) _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
