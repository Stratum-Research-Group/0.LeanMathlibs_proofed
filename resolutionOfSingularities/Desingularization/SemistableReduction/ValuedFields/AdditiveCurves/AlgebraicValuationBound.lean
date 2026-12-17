import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TranscendenceBasisTransfer
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds

theorem exists_valuation_bound_algebraic {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hw : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation k Ω w) (hLocUnifImmediate : LocalUniformization.LocalUniformizationOfImmediate k Ω w) : Thin k Ω w := by
  classical
  intro L hV hNontrivial
  have hLfin : Algebra.EssFiniteType k L := hV.1
  have hHBasic := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  obtain ⟨s, hs, hsepL⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  set f : s → Ω := fun y => ((y : L) : Ω) with hfdef
  have hf : AlgebraicIndependent k f := hs.1.map' (f := L.val) Subtype.val_injective
  set K0 := adjoin k ((↑) '' (s : Set L) : Set Ω)
  have hK0 : (adjoin k (s : Set L)).map L.val = K0 := by rw [adjoin_map]; rfl
  have hsep : ∀ a ∈ L, IsSeparable K0 a := by
    intro a ha
    have := isSeparable_transfer L (adjoin k (s : Set L)) (Algebra.IsSeparable.isSeparable _ (⟨a, ha⟩ : L))
    rwa [hK0] at this
  obtain ⟨t, ht⟩ := fg_top k L
  set G : Finset Ω := t.image (fun y : L => (y : Ω))
  have hGL : ∀ g ∈ G, g ∈ L := by
    intro g hg; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hg; exact y.2
  have hLG : L ≤ adjoin k (G : Set Ω) := by
    intro a ha
    have h1 : (⟨a, ha⟩ : L) ∈ adjoin k (t : Set L) := by rw [ht]; trivial
    have h2 : a ∈ (adjoin k (t : Set L)).map L.val := ⟨⟨a, ha⟩, h1, rfl⟩
    rw [adjoin_map] at h2
    simpa [G] using h2
  have key : ∀ x : L, ∀ hx : x ∈ s, ∃ (M C : IntermediateField k Ω),
      Algebra.EssFiniteType k M ∧ M ≤ L ∧ (∀ a, a ∈ C ↔ IsIntegral M a) ∧
      (∀ y ∈ s, y ≠ x → (y : Ω) ∈ M) ∧ ¬ IsIntegral M (x : Ω) ∧
      (∀ a ∈ L, IsSeparable (M ⊔ k⟮(x : Ω)⟯ : IntermediateField k Ω) a) ∧
      ∃ (ι : Type u) (g : ι → Ω), AlgebraicIndependent k g ∧ M = adjoin k (Set.range g) ∧
        Cardinal.mk ι + 1 = Algebra.trdeg k L := by
    intro x hx
    set i : s := ⟨x, hx⟩
    set gS : {y : s // y ≠ i} → Ω := fun y => f y.1
    set M := adjoin k (Set.range gS)
    have hrange : Set.range gS = f '' {y | y ≠ i} := by
      ext z; simp [gS]
    have hML : M ≤ L := adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact (y.1 : L).2)
    have hMs : ∀ y ∈ s, y ≠ x → (y : Ω) ∈ M := by
      intro y hy hyx
      exact subset_adjoin k _ ⟨⟨⟨y, hy⟩, fun h => hyx (congrArg Subtype.val h)⟩, rfl⟩
    refine ⟨M, (algebraicClosure M Ω).restrictScalars k, ?_, hML, ?_, hMs, ?_, ?_, ?_⟩
    · exact (essFiniteType_iff).2 ⟨(Set.finite_range gS).toFinset, by simp [M]⟩
    · intro a; rw [mem_restrictScalars, mem_algebraicClosure_iff']
    · intro hint
      have htr := hf.transcendental_adjoin (s := {y | y ≠ i}) (i := i) (by simp)
      rw [← hrange] at htr
      exact htr ((isAlgebraic_adjoin_iff).1 hint.isAlgebraic)
    · intro a ha
      refine Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction.isSeparable_mono ?_ (hsep a ha)
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx; exact (le_sup_right : k⟮(y : Ω)⟯ ≤ _) (mem_adjoin_simple_self k _)
      · exact (le_sup_left : M ≤ _) (hMs y hy hyx)
    · refine ⟨_, gS, hf.comp _ Subtype.val_injective, rfl, ?_⟩
      rw [← hs.cardinalMk_eq_trdeg, ← Cardinal.mk_option]
      exact Cardinal.mk_congr (Equiv.optionSubtypeNe i)
  choose M C hMfin hML hC hMs hxint hLsep ι g hg hMg htr using key
  by_cases hall : ∀ x : L, ∀ hx : x ∈ s, 0 < LocalUniformization.dist w (x : Ω) (C x hx)
  · exfalso
    apply hNontrivial
    have hd : ∀ x : L, ∃ d : Derivation k L Ω, ∀ hx : x ∈ s,
        (∀ y ∈ s, d y = if y = x then 1 else 0) ∧ ∃ B : ℝ≥0, ∀ a : L, w (d a) ≤ B * w (a : Ω) := by
      intro x
      by_cases hx : x ∈ s
      · obtain ⟨d, hd1, hd2⟩ := dual_ne_zero_of_pos (AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p hw) (AlgebraicallyClosedValuedField.ringEquiv_lift hw) (exists_derivation_extension hw)
          (exists_derivation_of_transcendental hw hHBasic) G hGL hLG s hsep x hx (C x hx)
          (SeparableTowerInduction.isAlgClosed_of_isIntegral (hC x hx))
          (fun y hy hyx => (hC x hx _).2 (isIntegral_algebraMap (x := (⟨_, hMs x hx y hy hyx⟩ : M x hx))))
          (hall x hx)
        exact ⟨d, fun _ => ⟨hd1, hd2⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose dd hdd using hd
    exact unbounded_of_dual (exists_derivation_extension hw) s hsep dd (fun x hx => (hdd x hx).1)
      (fun x hx => (hdd x hx).2)
  · push Not at hall
    obtain ⟨x, hx, hρ⟩ := hall
    obtain ⟨l, hMl, hlint, hlfin, hlh, hRS⟩ := isTerminal_of_eq_zero p hHBasic (AlgebraicallyClosedValuedField.isAlgebraicallyClosed_algebraicClosure hw)
      (AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le hw) hLocUnifImmediate hLfin (hMfin x hx) (hML x hx) x.2 (hLsep x hx) (hC x hx) (hxint x hx)
      (le_antisymm hρ zero_le)
    refine ⟨l, x, hlfin, ?_, hlh, hRS.1, hRS.2⟩
    have hl := trdeg_eq_of_transcendenceBasis l (g x hx) (fun j => hMl (by rw [hMg x hx]; exact subset_adjoin k _ ⟨j, rfl⟩))
      (hg x hx) (fun a ha => by rw [← hMg x hx]; exact hlint a ha)
    rw [← hl]; exact htr x hx

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
