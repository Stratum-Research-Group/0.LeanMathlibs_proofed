import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.WordExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isPoint_of_mem (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R :=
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

theorem forall₂_comp {α β γ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop}
    {l₁ : List α} {l₂ : List β} {l₃ : List γ} (h₁ : List.Forall₂ P l₁ l₂) (h₂ : List.Forall₂ Q l₂ l₃)
    (hS : ∀ a b c, P a b → Q b c → S a c) : List.Forall₂ S l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc h₂' => exact List.Forall₂.cons (hS _ _ _ hab hbc) (ih h₂')

theorem wordAt_of_liftedChain {j} {F F' : TorusVarietyWithBoundary k K j} {V V' : BirationalSpace k K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (hsame : SameFamiliesAt c c') (htor : c'.tor = c.tor) {R : Subalgebra k K} (hR : R ∈ V') {l : List (LocalPresentation k K)}
    (hl : c'.IsPresentationWordAt R l) : c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, hl'⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_comp hsame hl' (fun m m' p h1 h2 => by rw [← h1 R hR]; exact h2)

theorem mem_radicalIn_self {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) {f : K} (hf : f ∈ I) : f ∈ radicalIn R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem gaussNorm_C (w : SeminormPoint k K) {σ : Type} (f : K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have h0 : w.v 0 = 0 := by
    by_contra h
    have h1 := w.junk 0
    have h2 : (0 : K) ∈ w.R := w.R.zero_mem
    exact h ((w.supp 0 h2).2 (fun hu => hu.2.1 rfl))
  apply le_antisymm
  · apply RhoCriteria.gaussNorm_le
    intro d
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [h0]; exact w.nonneg f
  · have hb : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) := by
      refine ⟨max (w.v f) 0, ?_⟩
      rintro _ ⟨d, rfl⟩
      show w.v (coeff d (C f : MvPowerSeries σ K)) ≤ _
      rw [coeff_C]; split_ifs
      · exact le_max_left _ _
      · rw [h0]; exact le_max_right _ _
    have := le_ciSup hb 0
    rw [coeff_zero_C] at this
    exact this

theorem gaussNorm_wordExpansion_eq (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) :
    ∀ (l : List (LocalPresentation k K)), (∀ p ∈ l, Preserves p.τ R) → (∀ p ∈ l, ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) = w.v f) →
    ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f) = w.v f := by
  intro l
  induction l with
  | nil => intro _ _ f _; exact gaussNorm_C w f
  | cons p l ih =>
    intro hk hfix f hf
    have hkl : Preserves (wordExpansion l).τ R :=
      hA.word_keeps l R.zero_mem (fun q hq => hk q (List.mem_cons_of_mem _ hq))
    have h1 := hG.gaussNorm_compExpansion (ν := w.v) p.τ (wordExpansion l).τ (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (hk p List.mem_cons_self) hkl f hf
    show Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v (compExpansion p.τ (wordExpansion l).τ f) = _
    rw [h1]
    have h2 : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm (fun g => Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v (p.τ g)) ((wordExpansion l).τ f) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v ((wordExpansion l).τ f) := by
      unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm
      congr 1; funext d
      exact hfix p List.mem_cons_self _ (hkl f hf d)
    rw [h2]
    exact ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfix q (List.mem_cons_of_mem _ hq)) f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
