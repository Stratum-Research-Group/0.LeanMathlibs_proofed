import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem exists_mem_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) : (∀ a ∈ l₁, ∃ b ∈ l₂, P a b) ∧ (∀ b ∈ l₂, ∃ a ∈ l₁, P a b) := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨b', hb', h'⟩ := ih.1 x hx
        exact ⟨b', List.mem_cons.2 (Or.inr hb'), h'⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨a', ha', h'⟩ := ih.2 y hy
        exact ⟨a', List.mem_cons.2 (Or.inr ha'), h'⟩

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem isMember_iff_of_samePresentations {V V' : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SamePresentations c c') {R : Subalgebra vk.integer K} (hR : R ∈ V') (p : LocalPresentation vk K) : IsMember c' R p ↔ IsMember c R p := by
  obtain ⟨h1, h2⟩ := exists_mem_of_forall₂ hs
  unfold IsMember
  rw [ht]
  constructor
  · rintro (h | ⟨m', hm', hp⟩)
    · exact Or.inl h
    · obtain ⟨m, hm, he⟩ := h2 m' hm'
      exact Or.inr ⟨m, hm, by rw [← he R hR]; exact hp⟩
  · rintro (h | ⟨m, hm, hp⟩)
    · exact Or.inl h
    · obtain ⟨m', hm', he⟩ := h1 m hm
      exact Or.inr ⟨m', hm', by rw [he R hR]; exact hp⟩

theorem isStrictlyStable_of_samePresentations {V V' W : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SamePresentations c c') (hW : W ⊆ V') {J : IdealSheaf vk K} (h : IsStrictlyStable c W J) : IsStrictlyStable c' W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((isMember_iff_of_samePresentations c c' ht hs (hW hR) p).1 hp)⟩

theorem isStrictlyStable_of_samePresentations_symm {V V' W : ModelSpace vk K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SamePresentations c c') (hW : W ⊆ V') {J : IdealSheaf vk K} (h : IsStrictlyStable c' W J) : IsStrictlyStable c W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((isMember_iff_of_samePresentations c c' ht hs (hW hR) p).2 hp)⟩
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem strictlyStableIdealExtends (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hM : ModelProperties vk) (hCG : ExtendByClosureProperties vk) (hSt : StabilityProperties vk)
    (hCL : ChainLiftsToBlowup vk) (hBB : BlowupOfBlowupIsStableBlowup vk) : StrictlyStableIdealExtends vk := by
  intro A s V J hs hVo hVne hJ hcos
  have hXv : IsSeparatedVariety A.F.X := A.F.var
  have hmX : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : IsOpenSubspace (normalizedBlowup A.F.X s) (normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (normalizedBlowup A.F.X s) hs hWo
  have hVv : IsSeparatedVariety V := hV.openVar _ V _ hWv hVo hVne
  have hJ' : IsStrictlyStable c' V J := isStrictlyStable_of_samePresentations A.c c' hct hsame hVo.1 hJ
  have hcl : IsStrictlyStable c' (normalizedBlowup A.F.X s) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) := hSt.close c' hWv hWinv hVv hJ'
  obtain ⟨hinv, -⟩ := (hSt.sinv c' hWv hWinv).1 hcl
  obtain ⟨-, hCGeq, hCGcos, -⟩ := hCG hWv hVv hJ.1
  have hcos' : IsCosupportedIn (normalizedBlowup A.F.X s) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) (pullback A.F.X A.F.π) := by
    apply hCGcos _ hπW.1
    intro R hR
    rw [hI.pull_self hWv hπW.1 (hVo.1 hR)]
    exact hcos R hR
  have hst' : c'.IsStableIdeal (normalizedBlowup A.F.X s) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) := ⟨⟨hinv.1, hinv.2.1, hcos'⟩, hinv.2.2⟩
  obtain ⟨I, d, hIst, hnbl, hpull⟩ := hBB A.K A.j A.F A.c s c' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) hs
    (List.Forall₂.imp (fun m m' h R hR => by rw [h R hR]) hsame) hst'
  refine ⟨I, d, hIst, hnbl, fun R hR => ?_⟩
  rw [hpull R (hVo.1 hR)]
  simp only [idealMul, hCGeq R hR]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends
