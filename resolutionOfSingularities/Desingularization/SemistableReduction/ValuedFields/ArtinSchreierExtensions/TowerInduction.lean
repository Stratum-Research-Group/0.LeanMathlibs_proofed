import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselPolynomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Module

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {p : ℕ}

theorem tower_induction_step (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) (hIsoUp : IsomorphismLifts k Ω w) (hT4 : ValuedTowerProperties k Ω w)
    (hPGrp : LocalUniformization.IsPGroupExtension k Ω w p) (hAS : LocalUniformization.LocalUniformizationOfArtinSchreier k Ω w p)
    {D E M : IntermediateField k Ω} [IsAlgClosed D] {T : Ω} (hT : typeFourPoint w D T)
    (hE : (E : Set Ω) = henselization w (D ⊔ k⟮T⟯)) (hEM : E ≤ M) (hsep : ∀ a ∈ M, IsSeparable E a)
    (hne : E ≠ M) :
    ∃ (E' : IntermediateField k Ω) (T' : Ω), E < E' ∧ E' ≤ M ∧ typeFourPoint w D T' ∧
      (E' : Set Ω) = henselization w (D ⊔ k⟮T'⟯) := by
  have hIsoE : HasIsomorphicValueGroup w E := hHIso (D ⊔ k⟮T⟯) E hE
  have hDE : D ≤ E := fun x hx => by
    have hx' : x ∈ (E : Set Ω) := by
      rw [hE]
      exact HenselizationClosure.self_subset_henselization w _ ((le_sup_left : D ≤ D ⊔ k⟮T⟯) hx)
    exact hx'
  have h4 : ∀ a ∈ E, a ≠ 0 → ∃ c ∈ D, w (a - c) < w a := fun a ha ha0 =>
    (hT4 D T inferInstance hT).2.2.2 a (by rw [← hE]; exact ha) ha0
  obtain ⟨y, hyM, hyE, hyp⟩ :=
    hPGrp E M hIsoE hEM hsep hne (roots_of_hensel_polynomial hDE h4 p) (hensel_polynomial hDE h4)
  obtain ⟨y', hy'eq, hy'pos, hy'na⟩ := hAS D E T y inferInstance hE hT.1 hT.2 hyE hyp
  have hyle : k⟮y⟯ ≤ M := adjoin_simple_le_iff.2 hyM
  have hint : ∀ a ∈ E ⊔ k⟮y⟯, IsIntegral E a :=
    isIntegral_sup (L := k⟮y⟯) (fun a ha => (hsep a (hyle ha)).isIntegral)
  have hIsoE' : HasIsomorphicValueGroup w (E ⊔ k⟮y⟯) := (hIsoUp E hIsoE).2 _ le_sup_left hint
  have hh : henselization w (E ⊔ k⟮y⟯) = ((E ⊔ k⟮y⟯ : IntermediateField k Ω) : Set Ω) :=
    (hIsoUp _ hIsoE').1
  have hy' : y ∈ E ⊔ k⟮y⟯ := (le_sup_right : k⟮y⟯ ≤ E ⊔ k⟮y⟯) (mem_adjoin_simple_self k y)
  refine ⟨E ⊔ k⟮y⟯, y', lt_of_le_of_ne le_sup_left (fun h => hyE (h ▸ hy')),
    sup_le hEM hyle, ⟨hy'pos, hy'na⟩, ?_⟩
  rw [hy'eq, hh]

theorem finiteDimensional_of_le {F : IntermediateField k Ω} {E M : IntermediateField F Ω} (h : E ≤ M)
    [FiniteDimensional F M] : FiniteDimensional F E :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem tower_induction (hHIso : HenselizationHasIsomorphicValueGroup k Ω w) (hIsoUp : IsomorphismLifts k Ω w) (hT4 : ValuedTowerProperties k Ω w)
    (hPGrp : LocalUniformization.IsPGroupExtension k Ω w p) (hAS : LocalUniformization.LocalUniformizationOfArtinSchreier k Ω w p)
    {D F M : IntermediateField k Ω} [IsAlgClosed D] (hBaseLe : F ≤ M)
    [FiniteDimensional F (extendScalars hBaseLe)] (hsepM : ∀ a ∈ M, IsSeparable F a) :
    ∀ n : ℕ, ∀ (E : IntermediateField k Ω) (hFE : F ≤ E), E ≤ M →
      finrank F (extendScalars hBaseLe) - finrank F (extendScalars hFE) ≤ n →
      (∃ T, typeFourPoint w D T ∧ (E : Set Ω) = henselization w (D ⊔ k⟮T⟯)) →
      ∃ T₁, typeFourPoint w D T₁ ∧ (M : Set Ω) = henselization w (D ⊔ k⟮T₁⟯) := by
  have key : ∀ (E : IntermediateField k Ω) (hFE : F ≤ E), E ≤ M →
      (∃ T, typeFourPoint w D T ∧ (E : Set Ω) = henselization w (D ⊔ k⟮T⟯)) → E ≠ M →
      ∃ (E' : IntermediateField k Ω) (hFE' : F ≤ E'), E' ≤ M ∧
        finrank F (extendScalars hFE) < finrank F (extendScalars hFE') ∧
        finrank F (extendScalars hFE') ≤ finrank F (extendScalars hBaseLe) ∧
        ∃ T, typeFourPoint w D T ∧ (E' : Set Ω) = henselization w (D ⊔ k⟮T⟯) := by
    rintro E hFE hEM ⟨T, hT, hE⟩ hne
    obtain ⟨E', T', hlt, hE'M, hT', hE'⟩ := tower_induction_step hHIso hIsoUp hT4 hPGrp hAS hT hE hEM
      (fun a ha => isSeparable_mono hFE (hsepM a ha)) hne
    have hFE' : F ≤ E' := hFE.trans hlt.le
    have hle' : extendScalars hFE' ≤ extendScalars hBaseLe :=
      (extendScalars_le_extendScalars_iff _ _).2 hE'M
    haveI : FiniteDimensional F (extendScalars hFE') := finiteDimensional_of_le hle'
    have hle : extendScalars hFE ≤ extendScalars hFE' :=
      (extendScalars_le_extendScalars_iff _ _).2 hlt.le
    refine ⟨E', hFE', hE'M, ?_, finrank_le_of_le_right hle', T', hT', hE'⟩
    refine lt_of_le_of_ne (finrank_le_of_le_right hle) (fun heq => hlt.ne ?_)
    have hEq := eq_of_le_of_finrank_le hle heq.ge
    have h2 := congrArg (fun X : IntermediateField F Ω => (X : Set Ω)) hEq
    exact SetLike.coe_injective h2
  intro n
  induction n with
  | zero =>
    intro E hFE hEM hn hT
    by_cases hne : E = M
    · subst hne
      exact hT
    · obtain ⟨E', hFE', _, h1, h2, _⟩ := key E hFE hEM hT hne
      omega
  | succ n ih =>
    intro E hFE hEM hn hT
    by_cases hne : E = M
    · subst hne
      exact hT
    · obtain ⟨E', hFE', hE'M, h1, h2, hT'⟩ := key E hFE hEM hT hne
      exact ih E' hFE' hE'M (by omega) hT'

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
