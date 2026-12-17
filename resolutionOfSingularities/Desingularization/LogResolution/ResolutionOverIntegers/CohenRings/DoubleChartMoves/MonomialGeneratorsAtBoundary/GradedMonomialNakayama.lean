import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MoveLiftPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MonomialSpanOfCard
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedMonomialNakayama

open DirectSum Pointwise

universe u

theorem gradedMonomialNakayama : GradedMonomialNakayama.{u} := by
  intro A _ _ 𝒜 _ X ν d hX hd hν hc l
  classical
  set I : Ideal A := Ideal.span {y | y ∈ 𝒜 0 ∧ y ∈ Ideal.span (X : Set A)} with hI
  have hI0 : {y | y ∈ 𝒜 0 ∧ y ∈ Ideal.span (X : Set A)} ⊆ (𝒜 0 : Set A) := Set.inter_subset_left
  set P : Submodule A A := Ideal.span (𝒜 l : Set A) with hPdef
  have hfin := weightedMonomialsOfCardLt_finite 𝒜 hν hd (X := X) (X.card * (d - 1) + 1) l
  have hN : Ideal.span (hfin.toFinset : Set A) =
      Ideal.span (weightedMonomialsOfCardLt 𝒜 X ν (X.card * (d - 1) + 1) l) := by
    rw [Set.Finite.coe_toFinset]
  have hP : P ≤ Ideal.span (hfin.toFinset : Set A) ⊔ I • P := by
    refine Ideal.span_le.2 fun c hcl => ?_
    obtain ⟨w, hw, he⟩ := exists_monomialSpanOfCardLt_sub_mem_spanProdsOfCard 𝒜 hc (X.card * (d - 1) + 1) c
    have hcw : c = GradedRing.proj 𝒜 l w + GradedRing.proj 𝒜 l (c - w) := by
      rw [← map_add, add_sub_cancel, GradedRing.proj_apply, decompose_of_mem_same 𝒜 hcl]
    rw [SetLike.mem_coe, hcw, hN]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [GradedRing.proj_apply]
      exact decompose_mem_span_weightedMonomialsOfCardLt 𝒜 hX hν l hw
    · rw [GradedRing.proj_apply]
      exact decompose_mem_span_smul_span_of_subset_zero 𝒜 hI0 (spanProdsOfCard_le_span_zero_inf 𝒜 hX hd hν he) l
  obtain ⟨r, hr1, hrP⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian P) le_rfl hP
  have hIhom : I.IsHomogeneous 𝒜 := Ideal.homogeneous_span 𝒜 _ fun y hy => ⟨0, hI0 hy⟩
  have hNhom : (Ideal.span (hfin.toFinset : Set A)).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ fun y hy => ⟨l, ((Set.Finite.mem_toFinset hfin).1 hy).1⟩
  refine ⟨(decompose 𝒜 r 0 : A), SetLike.coe_mem _, ?_, hfin.toFinset, ?_, ?_⟩
  · have h0 := (Submodule.IsHomogeneous.mem_iff 𝒜 hIhom).1 hr1 0
    rw [← GradedRing.proj_apply, map_sub, GradedRing.proj_apply, GradedRing.proj_apply,
      decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at h0
    exact (Ideal.span_le.2 (Set.inter_subset_right : {y | y ∈ 𝒜 0 ∧ y ∈ Ideal.span (X : Set A)} ⊆
      ↑(Ideal.span (X : Set A)))) h0
  · intro μ hμ
    obtain ⟨hμl, s, hs, _, k, rfl⟩ := (Set.Finite.mem_toFinset hfin).1 hμ
    refine ⟨hμl, fun x => s.count x, k, ?_⟩
    rw [Finset.prod_multiset_count_of_subset s X (fun x hx => hs x (Multiset.mem_toFinset.1 hx))]
  · intro c hcl
    have hrc : r * c ∈ Ideal.span (hfin.toFinset : Set A) :=
      hrP (Submodule.smul_mem_pointwise_smul c r P (Ideal.subset_span hcl))
    have h := (Submodule.IsHomogeneous.mem_iff 𝒜 hNhom).1 hrc (0 + l)
    rwa [coe_decompose_mul_add_of_right_mem 𝒜 hcl] at h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedMonomialNakayama
