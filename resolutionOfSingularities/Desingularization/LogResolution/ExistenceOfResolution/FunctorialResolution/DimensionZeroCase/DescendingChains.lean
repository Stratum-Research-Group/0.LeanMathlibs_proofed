import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.DescendingChains
open TopologicalSpace Order

universe u

section

variable {X : Type u} [TopologicalSpace X]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint (x : X) : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint_lt_of_specializes_ne [T0Space X] {x η : X} (h : x ⤳ η) (hne : x ≠ η) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint η < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint x := by
  refine lt_of_le_of_ne ?_ ?_
  · change closure {η} ⊆ closure {x}
    exact h.closure_subset
  · intro he
    have h2 : η ⤳ x := by
      rw [specializes_iff_mem_closure]
      have : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint x : Set X) := subset_closure rfl
      rw [← he] at this
      exact this
    exact hne (h.antisymm h2).eq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.exists_generization_not_mem [NoetherianSpace X] [QuasiSober X] {S : Set X} (hS : IsClosed S) (hi : interior S = ∅)
    (η : X) : ∃ g, g ∉ S ∧ g ⤳ η := by
  classical
  let B : Set X := ⋃₀ {Z | Z ∈ irreducibleComponents X ∧ ¬ Z ⊆ S}
  have hfin : {Z | Z ∈ irreducibleComponents X ∧ ¬ Z ⊆ S}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1
  have hB : IsClosed B := by
    show IsClosed (⋃₀ _)
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  by_cases hηB : η ∈ B
  · obtain ⟨Z, ⟨hZc, hZS⟩, hηZ⟩ := hηB
    obtain ⟨g, hg⟩ := QuasiSober.sober hZc.1
      (isClosed_of_mem_irreducibleComponents Z hZc)
    refine ⟨g, fun hgS => hZS ?_, hg.specializes hηZ⟩
    rw [← hg.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hgS) hS
  · exfalso
    have hsub : Bᶜ ⊆ S := by
      intro y hy
      have hy' : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨Z, hZc, hyZ⟩ := hy'
      by_contra hyS
      by_cases hZS : Z ⊆ S
      · exact hyS (hZS hyZ)
      · exact hy ⟨Z, ⟨hZc, hZS⟩, hyZ⟩
    have : η ∈ interior S := interior_maximal hsub hB.isOpen_compl hηB
    rw [hi] at this
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.descending_chain_eq_empty_of_topologicalKrullDim_le (X : Type u) [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] [T0Space X]
    (S : ℕ → Set X) (hc : ∀ j, IsClosed (S j)) (hi : interior (S 0) = ∅)
    (hs : ∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) :
    ∀ j : ℕ, topologicalKrullDim X ≤ (j : WithBot ℕ∞) → S j = ∅ := by
  have chain : ∀ i : ℕ, ∀ η ∈ S i, ∃ p : LTSeries (IrreducibleCloseds X), p.length = i + 1 ∧ p.head = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint η := by
    intro i
    induction i with
    | zero =>
      intro η hη
      obtain ⟨g, hgS, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.exists_generization_not_mem (hc 0) hi η
      have hne : g ≠ η := fun h => hgS (h ▸ hη)
      exact ⟨(RelSeries.singleton _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint g)).cons (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint η) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint_lt_of_specializes_ne hg hne), rfl, rfl⟩
    | succ i ih =>
      intro η hη
      have : ∃ x ∈ S i, x ⤳ η ∧ x ≠ η := by
        by_contra hno
        push Not at hno
        exact (hs i).2 η ((hs i).1 hη) hno hη
      obtain ⟨x, hx, hxη, hne⟩ := this
      obtain ⟨p, hpl, hph⟩ := ih x hx
      have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint η < p.head := hph ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint_lt_of_specializes_ne hxη hne
      refine ⟨p.cons (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.closurePoint η) hlt, ?_, rfl⟩
      rw [RelSeries.cons_length, hpl]
  intro j hj
  by_contra hne
  obtain ⟨η, hη⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨p, hpl, -⟩ := chain j η hη
  have h1 := LTSeries.length_le_krullDim p
  have h2 : ((j + 1 : ℕ) : WithBot ℕ∞) ≤ (j : WithBot ℕ∞) := by
    rw [← hpl]
    exact h1.trans hj
  have h3 : j + 1 ≤ j := by exact_mod_cast h2
  omega

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.descending_chain_eq_empty_of_krullDim_le : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StratificationTerminatesByDimension.{u} := by
  intro X _ _ _ _ S hc hi hs j hj
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.descending_chain_eq_empty_of_topologicalKrullDim_le X S hc hi hs j hj

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DimensionZeroCase.DescendingChains
