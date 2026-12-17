import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackMonomials

universe u

theorem mem_adjoin_restrictScalars_of_mem {k K' : Type u} [Field k] [Field K'] [Algebra k K'] (L : IntermediateField k K') (S : Set K')
    (y : K') (hy : y ∈ L) : y ∈ (IntermediateField.adjoin L S).restrictScalars k := by
  rw [IntermediateField.mem_restrictScalars]
  exact IntermediateField.adjoin.range_algebraMap_subset L S ⟨⟨y, hy⟩, rfl⟩

theorem adjoin_range_eq_top_of_adjoin_union_eq_top {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (L : IntermediateField k K') (hL : ∀ a, i a ∈ L)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    IntermediateField.adjoin L (Set.range v) = ⊤ := by
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      (IntermediateField.adjoin L (Set.range v)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact mem_adjoin_restrictScalars_of_mem L _ _ (hL a)
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  rw [hgen] at hle
  rw [eq_top_iff]
  intro x _
  have hx := hle (IntermediateField.mem_top (x := x))
  rwa [IntermediateField.mem_restrictScalars] at hx

theorem isAlgebraic_adjoin_of_adjoin_eq_top {L K' : Type u} [Field L] [Field K'] [Algebra L K'] (S : Set K')
    (htop : IntermediateField.adjoin L S = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin L S) K' := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin L S := by rw [htop]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases hs0 : s = 0
  · subst hs0; simp only [div_zero]; exact isAlgebraic_zero
  refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin L S) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simp at h1
    exact hs0 (congrArg Subtype.val h1)
  · simp
    field_simp
    ring

theorem trdeg_le_trdeg_add_card {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    Algebra.trdeg k K' ≤ Algebra.trdeg k K + Fintype.card ι := by
  have h1 := trdeg_add_eq k i.fieldRange (A := K')
  have h2 : Algebra.trdeg k i.fieldRange = Algebra.trdeg k K :=
    (AlgEquiv.trdeg_eq (AlgEquiv.ofInjectiveField i)).symm
  have halg := isAlgebraic_adjoin_of_adjoin_eq_top (L := i.fieldRange) (Set.range v)
    (adjoin_range_eq_top_of_adjoin_union_eq_top i v _ (fun a => i.mem_fieldRange.2 ⟨a, rfl⟩) hgen)
  have h3 : Algebra.trdeg i.fieldRange K' ≤ Cardinal.mk (Set.range v) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk _ _
  have h4 : Cardinal.mk (Set.range v) ≤ (Fintype.card ι : Cardinal) := by
    classical
    rw [Cardinal.mk_fintype]
    exact_mod_cast Fintype.card_range_le v
  rw [← h1, h2]
  gcongr
  exact h3.trans h4

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePullbackMonomials
