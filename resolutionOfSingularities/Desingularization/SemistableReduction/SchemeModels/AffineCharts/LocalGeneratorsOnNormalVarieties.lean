import Desingularization.SemistableReduction.SchemeModels.AffineCharts.SpanIn
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace AffineCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image (I : S.IdealSheafData) (V : S.affineOpens) (y : S) (hyV : y ∈ (V : S.Opens)) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra y) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (Desingularization.SemistableReduction.SchemeModels.AffineCharts.sectionsToField M V (Desingularization.SemistableReduction.SchemeModels.AffineCharts.genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  apply Set.Subset.antisymm
  · rintro f ⟨x, hx, hf⟩
    obtain rfl := stalkSubalgebra_injective M hx
    refine spanIn_subset_spanIn ?_ hf
    intro z hz
    obtain ⟨U, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨hU, a, ha, rfl⟩ := Set.mem_iUnion.1 hz
    exact stalkToField_germ_mem_spanIn M I U V _ hU hyV a ha
  · intro f hf
    refine ⟨y, rfl, spanIn_subset_spanIn ?_ hf⟩
    rintro _ ⟨a, ha, rfl⟩
    apply mem_spanIn_of_mem
    exact Set.mem_iUnion.2 ⟨V, Set.mem_iUnion.2 ⟨hyV, ⟨a, ha, stalkToField_germ M (V : S.Opens) y hyV a⟩⟩⟩

theorem isIntegrallyClosed_stalkSubalgebra_of_isNormalVariety (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (x : S) : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  obtain ⟨s, -, -, hs, hEq⟩ := hW.1
  have hx : M.stalkSubalgebra x ∈ M.spaceOfStalks := Set.mem_range_self x
  rw [hEq] at hx
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hx
  exact (hB.pt ⟨A, hs A hA, hxA⟩).2.2.2.2.2.1

theorem eq_inv_pow_mul_pow_mul {f : K} (hf : f ≠ 0) (n : ℕ) (t : K) : t = (f⁻¹) ^ n * (f ^ n * t) := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf, one_pow, one_mul]

theorem exists_local_generators (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (I : S.IdealSheafData) {C : Subalgebra k K}
    (hC : Desingularization.LogRegularModels.IsAffineChart C) (hCW : _root_.Desingularization.LogRegularModels.spec C ⊆ M.spaceOfStalks) (R : Subalgebra k K) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec C) :
    ∃ f ∈ C, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec C, _root_.Desingularization.LogRegularModels.IsUnitIn R' f → M.idealOfIdealSheaf I R' = _root_.Desingularization.LogRegularModels.spanIn R' T := by
  have hCl : ∀ x : S, IsIntegrallyClosed (M.stalkSubalgebra x) :=
    fun x => isIntegrallyClosed_stalkSubalgebra_of_isNormalVariety M hB hW x
  obtain ⟨y, rfl⟩ := hCW hR
  obtain ⟨U, hU, hyU⟩ := exists_isAffineOpen_mem y
  have hg : genericPoint S ∈ U := genericPoint_mem hyU
  have hD : _root_.Desingularization.LogRegularModels.IsAffineChart (chartSubalgebra M U hg) :=
    isChart_chartSubalgebra M hB hCl hU hg
  have hRD := stalkSubalgebra_mem_spec_chartSubalgebra M hB hU y hyU
  obtain ⟨f, hfC, g, hgD, hfR, hgR, hfg⟩ := hB.refine hC hD hR hRD
  have hf0 : f ≠ 0 := hfR.2.1
  have hg0 : g ≠ 0 := hgR.2.1
  let V : S.affineOpens := ⟨U, hU⟩
  have hGD : sectionsToField M U hg '' (I.ideal V : Set Γ(S, U)) ⊆ (chartSubalgebra M U hg : Set K) := by
    rintro _ ⟨a, -, rfl⟩
    exact (mem_chartSubalgebra M).2 ⟨a, rfl⟩
  obtain ⟨T1, hT1G, hT1fin, hT1span⟩ := hB.fin_span (hB.chart hD).1 hGD
  have hT1C : ∀ t ∈ T1, ∃ n : ℕ, f ^ n * t ∈ C := by
    intro t ht
    have ht' : t ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (chartSubalgebra M U hg) g :=
      Algebra.subset_adjoin (Set.mem_union_left _ (hGD (hT1G ht)))
    rw [← hfg] at ht'
    exact (hB.mem_away hfC hf0).1 ht'
  choose! n hn using hT1C
  refine ⟨f, hfC, hfR, (fun t => f ^ n t * t) '' T1, hT1fin.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hn t ht
  · intro R' hR' hfR'
    have h1 : R' ∈ _root_.Desingularization.LogRegularModels.spec
        (Desingularization.SemistableReduction.BirationalAlgebra.away C f) := by
      rw [(hB.away_chart hC hfC hf0).2]
      exact ⟨hR', hfR'⟩
    rw [hfg, (hB.away_chart hD hgD hg0).2] at h1
    obtain ⟨z, hzU, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec M hB hU hg R' h1.1
    have hDz : chartSubalgebra M U hg ≤ M.stalkSubalgebra z := chartSubalgebra_le_stalkSubalgebra M U z hzU
    rw [idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image M I V z hzU]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      intro x hx
      have hxD : x ∈ _root_.Desingularization.LogRegularModels.spanIn (chartSubalgebra M U hg) T1 := by
        rw [hT1span]
        exact mem_spanIn_of_mem hx
      refine spanIn_subset_spanIn ?_ (spanIn_mono_left hDz hxD)
      intro t ht
      have hm := mul_mem_spanIn (pow_mem hfR'.2.2 (n t))
        (mem_spanIn_of_mem (R := M.stalkSubalgebra z) (Set.mem_image_of_mem (fun t => f ^ n t * t) ht))
      rwa [← eq_inv_pow_mul_pow_mul hf0] at hm
    · apply spanIn_subset_spanIn
      rintro _ ⟨t, ht, rfl⟩
      exact mul_mem_spanIn (pow_mem hfR'.1 _) (mem_spanIn_of_mem (hT1G ht))
end AffineCharts
end Desingularization.SemistableReduction.SchemeModels
