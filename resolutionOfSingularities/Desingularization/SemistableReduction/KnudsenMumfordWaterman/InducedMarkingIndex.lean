import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegerSpan

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Classical in
theorem inducedFamilyMarksOfIndexEq_of_simplexIndexNeZero (hTightSimplexLatticeSaturated : TightSimplexLatticeSaturated) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) (hExistsUniqueBoxRepresentative : ExistsUniqueBoxRepresentative) (hSimplexIndexNeZero : SimplexIndexNeZero) : InducedFamilyMarksOfIndexEq := by
  intro n r D hD i ρ R hch S hT hI hfree hidx M' hM' hmk
  have hρ : D.s.IsSimplex i ρ := hch.1.isTight
  have hR : R = ρ := by
    rcases hch.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hfree
  have hmu : D.markedPoint i ρ = 0 := by
    unfold SubdivisionStepData.markedPoint markedPointOf
    split_ifs with h
    · exact absurd h hfree
    · rfl
  have hG : D.chartGenerators i ρ R = insert 0 ρ := by
    show insert (D.markedPoint i ρ) R = _
    rw [hmu, hR]
  have hS_B : S ⊆ D.chartRefinedPoints i ρ R := hT.1
  have hSA' : ∀ a ∈ S, a ∈ D.A' i := fun a ha => (Finset.mem_filter.1 (hS_B ha)).1
  have hScone : ∀ a ∈ S, a ∈ finiteCone ρ := by
    intro a ha
    have h1 := (Finset.mem_filter.1 (hS_B ha)).2
    rw [hG] at h1
    refine finiteCone_subset_finiteCone_of_mem (fun v hv => ?_) h1
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact zero_mem_finiteCone_self ρ
    · exact self_mem_finiteCone_of_mem hv
  have hρA : ρ ⊆ D.s.A i := hρ.1
  have hSzs : ∀ a ∈ S, a ∈ intSpan ρ := by
    intro a ha
    obtain ⟨-, -, -, -, -, -, hrep⟩ := hMarkedPointDecompOnSimplex n r D hD i ρ hρ a (hScone a ha)
    rw [hrep, hmu, smul_zero, zero_add]
    exact sum_smul_mem_intSpan ρ _ (fun b _ => ((hD.pts i a).1 (hSA' a ha)).2.2.2 b)
  have hSint : ∀ a ∈ S, IsIntegral a := fun a ha =>
    isIntegral_of_mem_intSpan (fun b hb => (hD.st.mem i b (hρA hb)).1) (hSzs a ha)
  have hZN : intSpan ρ ≤ D.X.spanLattice i D.s.c ρ := by
    rw [AddSubgroup.closure_le]
    intro a ha
    have hA := hD.st.mem i a (hρA ha)
    show a ∈ D.X.lattice i D.s.c ∧ a ∈ ratSpan ρ
    exact ⟨⟨hA.1, 1, by rw [hA.2.2]; simp⟩, Submodule.subset_span ha⟩
  have hZSH : intSpan S ≤ D.X.spanLattice i (D.e * D.s.c) S := by
    rw [AddSubgroup.closure_le]
    intro a ha
    show a ∈ D.X.lattice i (D.e * D.s.c) ∧ a ∈ ratSpan S
    exact ⟨⟨hSint a ha, 1, by rw [((hD.pts i a).1 (hSA' a ha)).2.1]; push_cast; ring⟩,
      Submodule.subset_span ha⟩
  have hZSρ : intSpan S ≤ intSpan ρ := intSpan_le_of_forall_mem hSzs
  have hspS : ratSpan S ≤ ratSpan ρ := Submodule.span_le.2 (fun a ha => mem_ratSpan_of_mem_intSpan (hSzs a ha))
  have hHN : D.X.spanLattice i (D.e * D.s.c) S ≤ D.X.spanLattice i D.s.c ρ := by
    intro p hp
    have hp' : p ∈ D.X.lattice i (D.e * D.s.c) ∧ p ∈ ratSpan S := hp
    obtain ⟨⟨hpi, k, hk⟩, hps⟩ := hp'
    show p ∈ D.X.lattice i D.s.c ∧ p ∈ ratSpan ρ
    exact ⟨⟨hpi, D.e * k, by rw [hk]; push_cast; ring⟩, hspS hps⟩
  have hinf : D.X.spanLattice i (D.e * D.s.c) S ⊓ intSpan ρ = intSpan S := by
    apply le_antisymm
    · intro p hp
      obtain ⟨hpH, hpZ⟩ := AddSubgroup.mem_inf.1 hp
      have hpH' : p ∈ D.X.lattice i (D.e * D.s.c) ∧ p ∈ ratSpan S := hpH
      refine hTightSimplexLatticeSaturated n r D hD i ρ R hch S hT hI p ?_ hpH'.1 hpH'.2
      rw [hG]
      exact AddSubgroup.closure_mono (Finset.coe_subset.2 (Finset.subset_insert 0 ρ)) hpZ
    · exact le_inf hZSH hZSρ
  have hV : D.X.index i D.s.c ρ ≠ 0 := hSimplexIndexNeZero n r D.X D.s hD.good hD.st hD.simp i ρ hρ
  have hsup : D.X.spanLattice i D.s.c ρ ≤ D.X.spanLattice i (D.e * D.s.c) S ⊔ intSpan ρ := by
    have e1 := AddSubgroup.relIndex_sup_right (D.X.spanLattice i (D.e * D.s.c) S) (intSpan ρ)
    have e2 : (intSpan ρ).relIndex (D.X.spanLattice i (D.e * D.s.c) S) =
        (intSpan S).relIndex (D.X.spanLattice i (D.e * D.s.c) S) := by
      rw [← AddSubgroup.inf_relIndex_right (intSpan ρ), inf_comm, hinf]
    have e3 := AddSubgroup.relIndex_mul_relIndex (intSpan ρ) (D.X.spanLattice i (D.e * D.s.c) S ⊔ intSpan ρ)
      (D.X.spanLattice i D.s.c ρ) le_sup_right (sup_le hHN hZN)
    unfold RationalConeComplex.index at hidx hV
    rw [e1, e2, hidx] at e3
    apply AddSubgroup.relIndex_eq_one.1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hV) (e3.trans (mul_one _).symm)
  obtain ⟨m, hmM, hmbox⟩ := hmk
  have hmN : m ∈ D.X.spanLattice i D.s.c ρ := by
    show m ∈ D.X.lattice i D.s.c ∧ m ∈ ratSpan ρ
    exact ⟨(hM'.mem i m hmM).1, mem_ratSpan_of_mem_halfOpenBox hmbox⟩
  obtain ⟨p, hpH, z, hz, hpz⟩ := AddSubgroup.mem_sup.1 (hsup hmN)
  have hpH' : p ∈ D.X.lattice i (D.e * D.s.c) ∧ p ∈ ratSpan S := hpH
  obtain ⟨q, ⟨hqbox, hpq⟩, -⟩ := hExistsUniqueBoxRepresentative (r i) S p hI hpH'.2
  have hqH : q ∈ D.X.spanLattice i (D.e * D.s.c) S := by
    have := (D.X.spanLattice i (D.e * D.s.c) S).sub_mem hpH (hZSH hpq)
    rwa [sub_sub_cancel] at this
  have hqH' : q ∈ D.X.lattice i (D.e * D.s.c) ∧ q ∈ ratSpan S := hqH
  refine ⟨q, ⟨hqH'.1, ρ, m, hρ, hfree, hmM, hmbox, finiteCone_subset_finiteCone_of_mem hScone (mem_finiteCone_of_mem_halfOpenBox hqbox), ?_⟩, hqbox⟩
  have h1 : q - m = -z - (p - q) := by rw [← hpz]; abel
  rw [h1]
  exact (intSpan ρ).sub_mem ((intSpan ρ).neg_mem hz) (hZSρ hpq)

end Desingularization.SemistableReduction.RationalConeComplexes
