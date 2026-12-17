import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNormWords
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isPoint_of_mem_variety (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R :=
  let ⟨A, h1, h2, _⟩ := hV.pt hW hR; ⟨A, h1, h2⟩

theorem exists_mem_of_forall₂_of_mem {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

theorem forall₂_trans {α β γ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop}
    {l₁ : List α} {l₂ : List β} {l₃ : List γ} (h₁ : List.Forall₂ P l₁ l₂) (h₂ : List.Forall₂ Q l₂ l₃)
    (hS : ∀ a b c, P a b → Q b c → S a c) : List.Forall₂ S l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc h₂' => exact List.Forall₂.cons (hS _ _ _ hab hbc) (ih h₂')

theorem wordAt_of_sameAt {j} {F F' : EquivariantVarietyWithBoundary vk K j} {V V' : ModelSpace vk K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (hsame : SamePresentations c c') (htor : c'.tor = c.tor) {R : Subalgebra vk.integer K} (hR : R ∈ V') {l : List (LocalPresentation vk K)}
    (hl : c'.IsPresentationWordAt R l) : c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, hl'⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_trans hsame hl' (fun m m' p h1 h2 => by rw [← h1 R hR]; exact h2)

theorem mem_radical_of_mem {R : Subalgebra vk.integer K} {I : Set K} (hI : I ⊆ R) {f : K} (hf : f ∈ I) : f ∈ radical R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem gaussNorm_C (w : SeminormPoint vk K) {σ : Type} (f : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have h0 : w.v 0 = 0 := by
    by_contra h
    have h2 : (0 : K) ∈ w.R := w.R.zero_mem
    exact h ((w.supp 0 h2).2 (fun hu => hu.2.1 rfl))
  apply le_antisymm
  · apply RhoCharacterization.gaussNorm_le_of_forall_coeff_le
    intro d
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [h0]; exact w.nonneg f
  · have hb : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) := by
      refine ⟨max (w.v f) 0, ?_⟩
      rintro _ ⟨d, rfl⟩
      show w.v (coeff d (C f : MvPowerSeries σ K)) ≤ _
      rw [coeff_C]
      split_ifs
      · exact le_max_left _ _
      · rw [h0]; exact le_max_right _ _
    have := le_ciSup hb 0
    rw [coeff_zero_C] at this
    exact this

theorem gaussNorm_word_eq_of_forall_mem (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) :
    ∀ (l : List (LocalPresentation vk K)), (∀ p ∈ l, MapsCoeffsInto p.τ R) → (∀ p ∈ l, ∀ f ∈ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (p.τ f) = w.v f) →
    ∀ f ∈ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f) = w.v f := by
  intro l
  induction l with
  | nil => intro _ _ f _; exact gaussNorm_C w f
  | cons p l ih =>
    intro hk hfix f hf
    have hkl : MapsCoeffsInto (expansionOfList l).τ R :=
      hA.word_keeps l R.zero_mem (fun q hq => hk q (List.mem_cons_of_mem _ hq))
    have h1 := hG.gaussNorm_compExpansion (ν := w.v) p.τ (expansionOfList l).τ (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) (hk p List.mem_cons_self) hkl f hf
    show Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (composeExpansions p.τ (expansionOfList l).τ f) = _
    rw [h1]
    have h2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm (fun g => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (p.τ g)) ((expansionOfList l).τ f) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v ((expansionOfList l).τ f) := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm
      congr 1
      funext d
      exact hfix p List.mem_cons_self _ (hkl f hf d)
    rw [h2]
    exact ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfix q (List.mem_cons_of_mem _ hq)) f hf

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
