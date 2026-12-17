import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialWeight
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StarConfigurations
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ExtensionInvariants
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RankTranscendenceBound
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem exists_ambientEmbedding {k : Type u} [Field k] : ambientEmbedding k := by
  intro K _ _ v
  classical
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · obtain ⟨Ω, _, _, w, ι, hι⟩ := ValuedFieldExtensions.AmbientCompletion.exists_extension v hv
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
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem exists_gluing (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hA : LocalUniformization.IsAbhyankar k Ω w) (hH : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) :
    ResidueGluing k Ω w := by
  classical
  intro L hL
  have := hL.1
  obtain ⟨x, hxL, hx⟩ := ValuedFieldExtensions.AbhyankarIndependence.exists_valuationIndependent hw L
  obtain ⟨W, hWL, hW⟩ := ValuedFieldExtensions.AbhyankarIndependence.exists_residuallyIndependent hw L
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    have := hW (MvPolynomial.X i) (fun d => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
      ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
    simpa using this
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
    exact ⟨c, ValuedFieldExtensions.RankResidueTranscendence.mem_integers_of_mem L hc, h⟩
  have hVS : ValuedFieldExtensions.RankResidueTranscendence.valueSpace w l ⊆ ValuedFieldExtensions.RankResidueTranscendence.valueSpace w L := by
    rintro m ⟨y, hyl, hy⟩
    exact ValuedFieldExtensions.RankResidueTranscendence.exists_value_approx L y hy fun i => himm _ (hyl i) (hy.1 i)
  have hRS : ValuedFieldExtensions.RankResidueTranscendence.rationalRankAddResidueTranscendenceDegree w l ⊆ ValuedFieldExtensions.RankResidueTranscendence.rationalRankAddResidueTranscendenceDegree w L := by
    rintro m ⟨y, hyl, hy⟩
    have hy1 : ∀ i, w (y i) = 1 := fun i => by
      have := hy (MvPolynomial.X i) (fun d => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
        ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
      simpa using this
    refine ValuedFieldExtensions.RankResidueTranscendence.exists_residue_approx hw L y hy fun i => ?_
    have hy0 : y i ≠ 0 := fun h => by
      have := hy1 i
      rw [h, map_zero] at this
      exact zero_ne_one this
    simpa [hy1 i] using himm _ (hyl i) hy0
  have hbV := ValuedFieldExtensions.RankResidueTranscendence.bddAbove_valueIndepCards hA hw L hL.1
  have hbR := ValuedFieldExtensions.RankResidueTranscendence.bddAbove_residueIndepCards hA hw L hL.1
  have hr : rationalRank k (restrict w L) ∈ ValuedFieldExtensions.RankResidueTranscendence.valueSpace w l := by
    refine ValuedFieldExtensions.RankResidueTranscendence.exists_value_approx l x hx fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨x i, hxL i⟩ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    exact ⟨t, ValuedFieldExtensions.RankResidueTranscendence.mem_integers_of_mem l ht, by rwa [Valuation.map_sub_swap]⟩
  have hs : residueTranscendenceDegree k (restrict w L) ∈ ValuedFieldExtensions.RankResidueTranscendence.rationalRankAddResidueTranscendenceDegree w l := by
    refine ValuedFieldExtensions.RankResidueTranscendence.exists_residue_approx hw l W hW fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨W i, hWL i⟩ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    refine ⟨t, ValuedFieldExtensions.RankResidueTranscendence.mem_integers_of_mem l ht, ?_⟩
    rw [Valuation.map_sub_swap]
    simpa [hW1 i] using h
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [ValuedFieldExtensions.RankResidueTranscendence.ratRank_eq, ValuedFieldExtensions.RankResidueTranscendence.ratRank_eq]
    exact ValuedFieldExtensions.RankResidueTranscendence.sSup_le_of_subset hVS hbV
  · have := le_csSup (hbV.mono hVS) hr
    rwa [← ValuedFieldExtensions.RankResidueTranscendence.ratRank_eq] at this
  · rw [ValuedFieldExtensions.RankResidueTranscendence.resTrdeg_eq, ValuedFieldExtensions.RankResidueTranscendence.resTrdeg_eq]
    exact ValuedFieldExtensions.RankResidueTranscendence.sSup_le_of_subset hRS hbR
  · have := le_csSup (hbR.mono hRS) hs
    rwa [← ValuedFieldExtensions.RankResidueTranscendence.resTrdeg_eq] at this

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
