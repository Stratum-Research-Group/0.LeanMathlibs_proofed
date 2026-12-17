import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueFunctionField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem isMinimalGeneratingSystem_of_comp_equiv {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {ξ : Subalgebra g.vE.integer K} {n c : ℕ}
    (y : Fin c → K) (e : Fin n ≃ Fin c) (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ (y ∘ e)) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem ξ y := by
  refine ⟨?_, fun g hg hs l => ?_⟩
  · rw [h.1, EquivLike.range_comp]
  · have := h.2 (g ∘ e) (fun l => hg _) (by
      rw [show (∑ l, (g ∘ e) l * (y ∘ e) l) = ∑ l, g l * y l from Equiv.sum_comp e (fun l => g l * y l)]
      exact hs) (e.symm l)
    simpa using this

theorem mem_spec_self {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (ξ : Subalgebra g.vE.integer K)
    [IsLocalRing ξ] : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ξ := by
  refine ⟨IsLocalRing.maximalIdeal ξ, (IsLocalRing.maximalIdeal.isMaximal ξ).isPrime, le_antisymm (fun x hx => _root_.Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ hx) ?_⟩
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · have hu : IsUnit b := by
      by_contra h
      exact hb ((IsLocalRing.mem_maximalIdeal b).2 h)
    exact ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem ξ b).1 hu).2

theorem existsMinimalGenerators_of_cutConsequencesOfHorizontal {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hCB : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMinimalGenerators g := by
  intro A ξ c hξ hπξ h
  obtain ⟨K', _, _, ρ, hρ, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueField_isFunctionField g A ξ hξ hπξ
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, hA₀, hξA₀⟩ := hξ'
  have hess : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType ξ := ⟨A₀, (hch A₀ hA₀).1, (hch A₀ hA₀).2.1, hξA₀⟩
  have hloc : IsLocalRing ξ := by
    obtain ⟨p, hp, rfl⟩ := hξA₀
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp
  obtain ⟨C, b, hsnc, hr, hcl⟩ := h
  set y : Fin c → A.K := fun l => C.y (b l) with hy
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    ext f
    constructor
    · rintro ⟨-, h⟩; exact h le_rfl
    · intro h; exact ⟨h.1, fun _ => h⟩
  have h2 : Set.range (fun i => (C.e i : A.K)) = ∅ := by
    rw [Set.range_eq_empty_iff, hr]; infer_instance
  have hN : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Set.range (Fin.elim0 : Fin 0 → A.K) ∪ Set.range y) := by
    rw [← h1, hcl, h2, Set.empty_union, Set.range_eq_empty (Fin.elim0 : Fin 0 → A.K), Set.empty_union]
  have hm := (hCB A.F.π ξ ξ ρ 0 c hess (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_self ξ) hρ ⟨C, b, hsnc, hr, hcl⟩ hπξ).2.2.2.2.2 Fin.elim0 y hN
  rw [Fin.elim0_append] at hm
  exact ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMinimalGeneratingSystem_of_comp_equiv y (finCongr (Nat.zero_add c)) hm⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
