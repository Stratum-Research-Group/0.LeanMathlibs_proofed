import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SumExponentValuation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivisorDefs
import Desingularization.SemistableReduction.AbhyankarInequality.AlgClosedEmbedding
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.AbhyankarInequality.RationalRankResidueTrdeg
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

theorem existsIsometricEmbeddingAlgClosed {k : Type u} [Field k] : ExistsIsometricEmbeddingAlgClosed k := by
  intro K _ _ v
  classical
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · obtain ⟨Ω, _, _, w, ι, hι⟩ := ImmediateExtensions.AlgClosedValuationExtension.exists_isAlgClosed_valuation_extension v hv
    let _ : Algebra k Ω := (ι.comp (algebraMap k K)).toAlgebra
    exact ⟨Ω, inferInstance, inferInstance, inferInstance, w,
      { ι with commutes' := fun c => rfl }, hι⟩
  · push Not at hv
    refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, 1,
      IsScalarTower.toAlgHom k K (AlgebraicClosure K), fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp
    · have h1 : v a = 1 := hv a ((Valuation.ne_zero_iff v).2 ha)
      rw [h1]
      refine Valuation.one_apply_of_ne_zero ?_
      simpa using ha

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem existsFinsetDeterminingRanks_of_abhyankarInequality (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) (hH : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) :
    ExistsFinsetDeterminingRanks k Ω w := by
  classical
  intro L hL
  have := hL.1
  obtain ⟨x, hxL, hx⟩ := ImmediateExtensions.AbhyankarIndependence.exists_multiplicativelyIndependentValues_of_mem hw L
  obtain ⟨W, hWL, hW⟩ := ImmediateExtensions.AbhyankarIndependence.exists_algebraicIndependentResidues_of_mem hw L
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    simpa using hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  refine ⟨Finset.univ.image (fun i => (⟨x i, hxL i⟩ : L)) ∪
    Finset.univ.image (fun i => (⟨W i, hWL i⟩ : L)), ?_, fun l hl happ => ?_⟩
  · intro h0
    rcases Finset.mem_union.1 h0 with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact hx.1 i (congrArg Subtype.val hi)
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      have : W i = 0 := congrArg Subtype.val hi
      have h1 := hW1 i
      rw [this, map_zero] at h1
      exact zero_ne_one h1
  obtain ⟨E, hE⟩ := (hH L).1
  have hImm := ((hH L).2.2.2 E hE).1
  have himm : ∀ a ∈ l, a ≠ 0 → ∃ c, IsIntegral L c ∧ w (a - c) < w a := fun a ha h0 => by
    have haE : a ∈ E := by
      have : a ∈ (E : Set Ω) := hE ▸ hl ha
      exact this
    obtain ⟨c, hc, h⟩ := hImm a haE h0
    exact ⟨c, ImmediateExtensions.ValuationSubalgebraRanks.isIntegral_of_mem L hc, h⟩
  have hVS : ImmediateExtensions.ValuationSubalgebraRanks.valIndepSizes w l ⊆ ImmediateExtensions.ValuationSubalgebraRanks.valIndepSizes w L := by
    rintro m ⟨y, hyl, hy⟩
    exact ImmediateExtensions.ValuationSubalgebraRanks.exists_multiplicativelyIndependentValues_mem_of_approx L y hy fun i => himm _ (hyl i) (hy.1 i)
  have hRS : ImmediateExtensions.ValuationSubalgebraRanks.resIndepSizes w l ⊆ ImmediateExtensions.ValuationSubalgebraRanks.resIndepSizes w L := by
    rintro m ⟨y, hyl, hy⟩
    have hy1 : ∀ i, w (y i) = 1 := fun i => by
      simpa using hy (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    refine ImmediateExtensions.ValuationSubalgebraRanks.exists_algebraicIndependentResidues_mem_of_approx hw L y hy fun i => ?_
    have hy0 : y i ≠ 0 := fun h => by
      have := hy1 i
      rw [h, map_zero] at this
      exact zero_ne_one this
    simpa [hy1 i] using himm _ (hyl i) hy0
  have hbV := ImmediateExtensions.ValuationSubalgebraRanks.bddAbove_valIndepSizes hA hw L hL.1
  have hbR := ImmediateExtensions.ValuationSubalgebraRanks.bddAbove_resIndepSizes hA hw L hL.1
  have hr : Desingularization.rationalRank (Desingularization.restrict w L) ∈ ImmediateExtensions.ValuationSubalgebraRanks.valIndepSizes w l := by
    refine ImmediateExtensions.ValuationSubalgebraRanks.exists_multiplicativelyIndependentValues_mem_of_approx l x hx fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨x i, hxL i⟩ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    exact ⟨t, ImmediateExtensions.ValuationSubalgebraRanks.isIntegral_of_mem l ht, by rwa [Valuation.map_sub_swap]⟩
  have hs : Desingularization.residueTrdeg k (Desingularization.restrict w L) ∈ ImmediateExtensions.ValuationSubalgebraRanks.resIndepSizes w l := by
    refine ImmediateExtensions.ValuationSubalgebraRanks.exists_algebraicIndependentResidues_mem_of_approx hw l W hW fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨W i, hWL i⟩ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    refine ⟨t, ImmediateExtensions.ValuationSubalgebraRanks.isIntegral_of_mem l ht, ?_⟩
    rw [Valuation.map_sub_swap]
    simpa [hW1 i] using h
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [ImmediateExtensions.ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup, ImmediateExtensions.ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup]
    exact ImmediateExtensions.ValuationSubalgebraRanks.sSup_le_sSup_of_subset hVS hbV
  · have := le_csSup (hbV.mono hVS) hr
    rwa [← ImmediateExtensions.ValuationSubalgebraRanks.rationalRank_restrict_eq_sSup] at this
  · rw [ImmediateExtensions.ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup, ImmediateExtensions.ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup]
    exact ImmediateExtensions.ValuationSubalgebraRanks.sSup_le_sSup_of_subset hRS hbR
  · have := le_csSup (hbR.mono hRS) hs
    rwa [← ImmediateExtensions.ValuationSubalgebraRanks.residueTrdeg_restrict_eq_sSup] at this

end

end Desingularization.SemistableReduction.AlgClosedValuedFields
