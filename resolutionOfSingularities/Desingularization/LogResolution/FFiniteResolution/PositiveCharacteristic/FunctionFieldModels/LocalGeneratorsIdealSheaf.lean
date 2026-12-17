import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SpanInSubalgebra
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem idealOfSheaf_stalkSubalgebra (I : S.IdealSheafData) (V : S.affineOpens) (y : S) (hyV : y ∈ (V : S.Opens)) :
    M.idealOfSheaf I (M.stalkSubalgebra y) = spanIn (M.stalkSubalgebra y) (sectionsToField M V (genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  ext f
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain rfl := stalkSubalgebra_injective M hx
    refine spanIn_subset_of_subset ?_ hf
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨U, hU, a, ha, rfl⟩ := hz
    exact stalkToField_germ_mem_spanIn M I U V x hU hyV a ha
  · intro hf
    refine ⟨y, rfl, ?_⟩
    refine spanIn_subset_of_subset ?_ hf
    rintro z ⟨c, hc, rfl⟩
    apply mem_spanIn_of_mem
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨V, hyV, c, hc, stalkToField_germ M V y hyV c⟩

theorem isIntegrallyClosed_stalkSubalgebra_of_isNormalSeparatedVariety (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hW : IsNormalSeparatedVariety M.space) (x : S) : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  obtain ⟨⟨s, -, -, hs, heq⟩, -⟩ := hW
  have hx : M.stalkSubalgebra x ∈ M.space := ⟨x, rfl⟩
  rw [heq] at hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.1 hx
  exact (hB.pt ⟨C, hs C hC, hxC⟩).2.2.2.2.2.1

theorem eq_inv_pow_mul_pow_mul {f : K} (hf : f ≠ 0) (n : ℕ) (t : K) : t = (f⁻¹) ^ n * (f ^ n * t) := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf, one_pow, one_mul]

theorem exists_finite_local_generators_idealOfSheaf (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hW : IsNormalSeparatedVariety M.space) (I : S.IdealSheafData) {C : Subalgebra k K}
    (hC : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart C) (hCW : spec C ⊆ M.space) (R : Subalgebra k K) (hR : R ∈ spec C) :
    ∃ f ∈ C, IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ spec C, IsUnitIn R' f → M.idealOfSheaf I R' = spanIn R' T := by
  obtain ⟨x, rfl⟩ := hCW hR
  let V : S.affineOpens := ⟨affineOpenAround x, isAffineOpen_affineOpenAround x⟩
  have hxV : x ∈ (V : S.Opens) := mem_affineOpenAround x
  have hN := isIntegrallyClosed_stalkSubalgebra_of_isNormalSeparatedVariety M hB hW
  have hBc := isAffineChart_chart M hB hN (isAffineOpen_affineOpenAround x) (genericPoint_mem hxV)
  obtain ⟨f, hfC, g, hgB, hfR, hgR, heq⟩ :=
    hB.refine hC hBc hR (stalkSubalgebra_mem_spec_chart M hB (isAffineOpen_affineOpenAround x) x hxV)
  have hf0 : f ≠ 0 := hfR.2.1
  have hg0 : g ≠ 0 := hgR.2.1
  have hNB := (hB.chart hBc).1
  have hsubB : sectionsToField M V (genericPoint_mem hxV) '' (I.ideal V : Set Γ(S, (V : S.Opens))) ⊆ chart M (affineOpenAround x) (genericPoint_mem hxV) := by
    rintro _ ⟨c, -, rfl⟩
    exact (mem_chart M).2 ⟨c, rfl⟩
  obtain ⟨G0, hG0, hG0f, hG0span⟩ := hB.fin_span hNB hsubB
  have hex : ∀ t ∈ G0, ∃ n : ℕ, f ^ n * t ∈ C := fun t ht => by
    have : t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway C f := by
      rw [heq]; exact Algebra.subset_adjoin (Or.inl (hsubB (hG0 ht)))
    exact (hB.mem_away hfC hf0).1 this
  choose! n hn using hex
  refine ⟨f, hfC, hfR, (fun t => f ^ n t * t) '' G0, hG0f.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hn t ht
  · intro R' hR' hfR'
    have h1 : R' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway C f) := by
      rw [(hB.away_chart hC hfC hf0).2]; exact ⟨hR', hfR'⟩
    rw [heq, (hB.away_chart hBc hgB hg0).2] at h1
    obtain ⟨y, hyV, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec_chart M hB (isAffineOpen_affineOpenAround x) _ _ h1.1
    rw [idealOfSheaf_stalkSubalgebra M I V y hyV]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset
      intro z hz
      have hz1 : z ∈ spanIn (chart M (affineOpenAround x) (genericPoint_mem hxV)) G0 := by
        rw [hG0span]; exact mem_spanIn_of_mem hz
      have hz2 := spanIn_mono_subalgebra (chart_le_stalkSubalgebra M (affineOpenAround x) y hyV) hz1
      refine spanIn_subset_of_subset ?_ hz2
      intro t ht
      rw [eq_inv_pow_mul_pow_mul hf0 (n t) t]
      exact mul_mem_spanIn (pow_mem hfR'.2.2 _) (mem_spanIn_of_mem ⟨t, ht, rfl⟩)
    · apply spanIn_subset_of_subset
      rintro _ ⟨t, ht, rfl⟩
      exact mul_mem_spanIn (pow_mem hfR'.1 _) (mem_spanIn_of_mem (hG0 ht))
end VarietyCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
