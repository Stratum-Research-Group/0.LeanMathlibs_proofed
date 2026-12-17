import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.SimplexIndex

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

theorem mem_ratSpan_of_mem_halfOpenBox {r : ℕ} (ρ : Finset (RatVec r)) (p : RatVec r) (hp : p ∈ halfOpenBox ρ) : p ∈ ratSpan ρ := by
  obtain ⟨a, -, rfl⟩ := hp
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem mem_ratSpan_of_mem_finiteCone {r : ℕ} (S : Finset (RatVec r)) (p : RatVec r) (hp : p ∈ finiteCone S) : p ∈ ratSpan S := by
  obtain ⟨a, -, rfl⟩ := hp
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem markedPoint_mem_ratSpan {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    D.markedPoint i ρ ∈ ratSpan ρ := by
  unfold SubdivisionStepData.markedPoint markedPointOf
  split_ifs with h
  · exact mem_ratSpan_of_mem_halfOpenBox ρ _ h.some_mem.2
  · exact Submodule.zero_mem _

theorem subset_of_isChart {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))}
    (hch : D.IsChart i ρ R) : R ⊆ ρ := by
  rcases hch.2 with ⟨-, rfl⟩ | ⟨-, b, -, -, rfl⟩
  · exact subset_rfl
  · exact Finset.erase_subset b ρ

theorem ratSpan_chartGenerators_le {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))}
    (hch : D.IsChart i ρ R) : ratSpan (D.chartGenerators i ρ R) ≤ ratSpan ρ := by
  rw [Submodule.span_le]
  intro p hp
  rw [SubdivisionStepData.chartGenerators, Finset.coe_insert] at hp
  rcases hp with rfl | hp
  · exact markedPoint_mem_ratSpan D i ρ
  · exact Submodule.subset_span (subset_of_isChart hch hp)

theorem mem_intSpan_chartGenerators {n : ℕ} {r : Fin n → ℕ} (hChartCoeffsOfCombination : ChartCoeffsOfCombination) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {i : Fin n}
    {ρ R : Finset (RatVec (r i))} (hch : D.IsChart i ρ R) (p : RatVec (r i)) (hpA : p ∈ D.A' i)
    (hpc : p ∈ finiteCone (D.chartGenerators i ρ R)) : p ∈ intSpan (D.chartGenerators i ρ R) := by
  obtain ⟨-, -, hx, hy⟩ := (hD.pts i p).1 hpA
  obtain ⟨a, ha, hpa⟩ := hpc
  obtain ⟨ξ, hξ0, hξM, hp⟩ : ∃ ξ : ℚ, 0 ≤ ξ ∧ (¬ Marks D.M i ρ → ξ = 0) ∧
      p = ξ • D.markedPoint i ρ + ∑ v ∈ R, a v • v := by
    by_cases hmR : D.markedPoint i ρ ∈ R
    · refine ⟨0, le_rfl, fun _ => rfl, ?_⟩
      rw [hpa, SubdivisionStepData.chartGenerators, Finset.insert_eq_of_mem hmR, zero_smul, zero_add]
    · by_cases hmk : Marks D.M i ρ
      · refine ⟨a (D.markedPoint i ρ), ha _, fun h => absurd hmk h, ?_⟩
        rw [hpa, SubdivisionStepData.chartGenerators, Finset.sum_insert hmR]
      · have hmu0 : D.markedPoint i ρ = 0 := by
          unfold SubdivisionStepData.markedPoint markedPointOf
          exact dif_neg hmk
        refine ⟨0, le_rfl, fun _ => rfl, ?_⟩
        rw [hpa, SubdivisionStepData.chartGenerators, Finset.sum_insert hmR, hmu0, smul_zero, zero_smul, zero_add]
  obtain ⟨h1, h2, -⟩ := hChartCoeffsOfCombination _ _ D hD i ρ R hch ξ a hξ0 ha hξM
  rw [← hp] at h1 h2
  obtain ⟨kx, hkx⟩ := hx
  rw [hp]
  refine AddSubgroup.add_mem _ ?_ (AddSubgroup.sum_mem _ fun v hv => ?_)
  · rw [← h1, hkx, Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [SubdivisionStepData.chartGenerators])) _
  · obtain ⟨kv, hkv⟩ := hy v
    rw [← h2 v hv, hkv, Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp [SubdivisionStepData.chartGenerators, hv])) _

theorem isTight_of_subset {r : ℕ} {B S T : Finset (RatVec r)} {g : RatVec r → ℚ} (hS : IsTight B g S) (hT : T ⊆ S) :
    IsTight B g T := by
  obtain ⟨hSB, m, hm, hmS⟩ := hS
  exact ⟨hT.trans hSB, m, hm, fun a ha => hmS a (hT ha)⟩

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem indexLeOnTightSimplex (hU : TightSimplexLatticeSaturated) (h43 : IndexDecreaseOfBoxPoint) (hfin : SimplexIndexNeZero) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hExistsUniqueCoordinates : ExistsUniqueCoordinates) : IndexLeOnTightSimplex := by
  intro n r D hD i ρ R hch S hS hSI
  have hρT : IsTight (D.s.A i) (D.s.w i) ρ := hch.1.isTight
  have hρfin : (intSpan ρ).relIndex (D.X.spanLattice i D.s.c ρ) ≠ 0 :=
    hfin n r D.X D.s hD.good hD.st hD.simp i ρ hρT
  have hSsub : ∀ p ∈ S, p ∈ D.A' i ∧ p ∈ finiteCone (D.chartGenerators i ρ R) := fun p hp => by
    have h := hS.1 hp
    unfold SubdivisionStepData.chartRefinedPoints at h
    exact Finset.mem_filter.1 h
  have hspS : ratSpan S ≤ ratSpan ρ := by
    rw [Submodule.span_le]
    intro p hp
    exact ConeRefinement.ratSpan_chartGenerators_le hch (ConeRefinement.mem_ratSpan_of_mem_finiteCone _ _ (hSsub p hp).2)
  have hle : D.X.spanLattice i (D.e * D.s.c) S ≤ D.X.spanLattice i D.s.c ρ := by
    intro p hp
    obtain ⟨⟨hpi, k, hk⟩, hps⟩ := (ConeRefinement.mem_spanLattice _ _ _ _ p).1 hp
    refine (ConeRefinement.mem_spanLattice _ _ _ _ p).2 ⟨⟨hpi, D.e * k, ?_⟩, hspS hps⟩
    rw [hk]
    push_cast
    ring
  have hSG : intSpan S ≤ intSpan (D.chartGenerators i ρ R) :=
    (AddSubgroup.closure_le _).2 fun p hp => ConeRefinement.mem_intSpan_chartGenerators hChartCoeffsOfCombination hD hch p (hSsub p hp).1 (hSsub p hp).2
  have heq : (intSpan S).addSubgroupOf (D.X.spanLattice i (D.e * D.s.c) S) =
      (intSpan (D.chartGenerators i ρ R)).addSubgroupOf (D.X.spanLattice i (D.e * D.s.c) S) := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    constructor
    · exact fun h => hSG h
    · intro h
      obtain ⟨hN, hsp⟩ := (ConeRefinement.mem_spanLattice _ _ _ _ _).1 x.2
      exact hU _ _ D hD i ρ R hch S hS hSI x h hN hsp
  have hidxS : D.X.index i (D.e * D.s.c) S =
      (intSpan (D.chartGenerators i ρ R)).relIndex (D.X.spanLattice i (D.e * D.s.c) S) := by
    unfold RationalConeComplex.index AddSubgroup.relIndex
    rw [heq]
  rcases hch.2 with ⟨hfree, hR⟩ | ⟨hmk, b, hb, hpos, hR⟩
  · have hmu0 : D.markedPoint i ρ = 0 := by
      unfold SubdivisionStepData.markedPoint markedPointOf
      exact dif_neg hfree
    have hG : intSpan (D.chartGenerators i ρ R) = intSpan ρ := by
      unfold intSpan SubdivisionStepData.chartGenerators
      rw [hmu0, hR, Finset.coe_insert, AddSubgroup.closure_insert_zero]
    refine ⟨?_, fun h => absurd h hfree⟩
    rw [hidxS, hG]
    exact AddSubgroup.relIndex_le_of_le_right hle hρfin
  · have hne : (D.M i ∩ halfOpenBox ρ).Nonempty := hmk
    have hmuE : D.markedPoint i ρ = hne.some := by
      unfold SubdivisionStepData.markedPoint markedPointOf
      exact dif_pos hne
    obtain ⟨hmM, hmB⟩ := hne.some_mem
    obtain ⟨θ, hθ, hμθ⟩ := hmB
    set μ := hne.some with hμdef
    let θ' : RatVec (r i) → ℚ := fun v => if v ∈ ρ then θ v else 0
    have hθ' : ∀ v, 0 ≤ θ' v ∧ θ' v < 1 := by
      intro v
      by_cases hv : v ∈ ρ
      · simp only [θ', if_pos hv]
        exact hθ v
      · simp only [θ', if_neg hv]
        exact ⟨le_rfl, zero_lt_one⟩
    have hμρ : μ = ∑ a ∈ ρ, θ' a • a := by
      rw [hμθ]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [θ', if_pos ha]
    have hμA : μ = ∑ a ∈ D.s.A i, θ' a • a := by
      rw [hμρ]
      refine Finset.sum_subset hρT.1 fun v _ hv => ?_
      simp only [θ', if_neg hv, zero_smul]
    have hco : IsCoordinates (D.s.A i) (D.s.w i) μ θ' := by
      refine ⟨fun v => (hθ' v).1, fun v hv => ?_, ?_, hμA⟩
      · have hv' : v ∉ ρ := fun h => hv (hρT.1 h)
        simp only [θ', if_neg hv']
      · refine ConeRefinement.isTight_of_subset hρT fun v hv => ?_
        have h := (Finset.mem_filter.1 hv).2
        by_contra hvρ
        simp only [θ', if_neg hvρ] at h
        exact lt_irrefl _ h
    have hμσ : μ ∈ D.X.cellCone i := (hD.mark.mem i μ hmM).2.1
    have hpt : IsPointed (D.s.A i) := ⟨D.X.l i, fun a ha => by
      rw [(hD.st.mem i a ha).2.2]
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD.st.cpos)⟩
    have hμc : μ ∈ finiteCone (D.s.A i) := by rw [hD.st.gen i]; exact hμσ
    have huniq := hExistsUniqueCoordinates _ _ _ μ hpt (hD.simp i) hμc
    have hpc : D.coords i μ b = θ' b := by
      unfold SubdivisionStepData.coords coordsOf
      rw [dif_pos ⟨θ', hco⟩]
      rw [huniq.unique (Exists.choose_spec (⟨θ', hco⟩ : ∃ a, IsCoordinates (D.s.A i) (D.s.w i) μ a)) hco]
    rw [hmuE, hpc] at hpos
    have hμN : μ ∈ D.X.spanLattice i D.s.c ρ :=
      (ConeRefinement.mem_spanLattice _ _ _ _ _).2 ⟨(hD.mark.mem i μ hmM).1, ConeRefinement.mem_ratSpan_of_mem_halfOpenBox ρ μ ⟨θ, hθ, hμθ⟩⟩
    have hzs : intSpan ρ ≤ D.X.spanLattice i D.s.c ρ := ConeRefinement.intSpan_le_spanLattice _ _ _ _ fun a ha => by
      obtain ⟨h1, -, h3⟩ := hD.st.mem i a (hρT.1 ha)
      exact ⟨h1, 1, by rw [h3]; simp⟩
    obtain ⟨-, -, -, hne0, hlt⟩ := h43 (r i) ρ (D.X.spanLattice i D.s.c ρ) θ' b μ (hD.simp i ρ hρT) hzs
      (fun p hp => ((ConeRefinement.mem_spanLattice _ _ _ _ p).1 hp).2) hρfin hθ' hb hpos hμρ hμN
    have hG : D.chartGenerators i ρ R = insert μ (ρ.erase b) := by
      unfold SubdivisionStepData.chartGenerators
      rw [hmuE, hR]
    have hlt' : D.X.index i (D.e * D.s.c) S < D.X.index i D.s.c ρ := by
      rw [hidxS, hG]
      exact lt_of_le_of_lt (AddSubgroup.relIndex_le_of_le_right hle hne0) hlt
    exact ⟨hlt'.le, fun _ => hlt'⟩

end Desingularization.SemistableReduction.RationalConeComplexes
