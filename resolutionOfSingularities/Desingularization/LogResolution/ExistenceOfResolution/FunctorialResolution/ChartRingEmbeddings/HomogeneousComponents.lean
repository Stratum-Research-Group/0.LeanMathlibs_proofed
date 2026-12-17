import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.HomogeneousComponents
open DirectSum

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.laurent_coefficients_eq_zero {K' K'' : Type*} [Field K'] [Field K''] [Algebra K' K''] {T : K''} (hT : Transcendental K' T)
    (s : Finset ℤ) (c : ℤ → K') (h : ∑ i ∈ s, algebraMap K' K'' (c i) * T ^ i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  have hT0 : T ≠ 0 := by
    intro h0; apply hT; rw [h0]; exact isAlgebraic_zero
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i ∈ s, 0 ≤ i + N := by
    refine ⟨∑ i ∈ s, |i|, fun i hi => ?_⟩
    have h1 := Finset.single_le_sum (f := fun i : ℤ => |i|) (fun _ _ => abs_nonneg _) hi
    have h2 := neg_abs_le i
    linarith
  let q : Polynomial K' := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (i + N).toNat
  have hq : Polynomial.aeval T q = 0 := by
    have e1 : Polynomial.aeval T q = ∑ i ∈ s, algebraMap K' K'' (c i) * T ^ (i + N).toNat := by
      simp only [q, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow]
    have e2 : ∀ i ∈ s, algebraMap K' K'' (c i) * T ^ (i + N).toNat =
        (algebraMap K' K'' (c i) * T ^ i) * T ^ N := by
      intro i hi
      rw [← zpow_natCast, Int.toNat_of_nonneg (hN i hi), zpow_add₀ hT0]
      ring
    rw [e1, Finset.sum_congr rfl e2, ← Finset.sum_mul, h, zero_mul]
  have hq0 : q = 0 := by
    by_contra hne
    exact hT ⟨q, hne, hq⟩
  intro i hi
  have h3 := congrArg (fun q : Polynomial K' => q.coeff (i + N).toNat) hq0
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h3
  rw [Finset.sum_eq_single i] at h3
  · simpa using h3
  · intro j hj hji
    rw [if_neg]
    intro heq
    apply hji
    have h4 := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg (hN _ hi), Int.toNat_of_nonneg (hN _ hj)] at h4
    omega
  · intro h5; exact absurd hi h5

section
variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
  {K' K'' : Type u} [Field K'] [Field K''] [Algebra K' K'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.homogeneous_components_match (ι : A →+* K'') {T : K''} (hT : Transcendental K' T)
    (hD : ∀ (l : ℤ), ∀ g ∈ 𝒜 l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l (ι g)) {a0 b0 : A} {g : K''} {l : ℤ}
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') T l g) (h : ι a0 = g * ι b0) (j : ℤ) :
    ι (decompose 𝒜 a0 (l + j)) = g * ι (decompose 𝒜 b0 j) := by
  classical
  have hT0 : T ≠ 0 := by
    intro h0; apply hT; rw [h0]; exact isAlgebraic_zero
  choose α hα using fun i => hD i _ (decompose 𝒜 a0 i).2
  choose β hβ using fun i => hD i _ (decompose 𝒜 b0 i).2
  obtain ⟨hh, rfl⟩ := hg
  set Sa := (decompose 𝒜 a0).support
  set Sb := (decompose 𝒜 b0).support
  let s : Finset ℤ := Sa ∪ Sb.image (fun j => l + j)
  have ha : ι a0 = ∑ i ∈ s, ι (decompose 𝒜 a0 i) := by
    conv_lhs => rw [← sum_support_decompose 𝒜 a0]
    rw [map_sum]
    refine Finset.sum_subset Finset.subset_union_left (fun i _ hi => ?_)
    rw [DFinsupp.notMem_support_iff.1 hi, ZeroMemClass.coe_zero, map_zero]
  have hb : ι b0 = ∑ i ∈ s, ι (decompose 𝒜 b0 (i - l)) := by
    conv_lhs => rw [← sum_support_decompose 𝒜 b0]
    rw [map_sum]
    have e1 : ∑ j ∈ Sb, ι (decompose 𝒜 b0 j) = ∑ i ∈ Sb.image (fun j => l + j), ι (decompose 𝒜 b0 (i - l)) := by
      rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show l + j - l = j by ring]
    rw [e1]
    refine Finset.sum_subset Finset.subset_union_right (fun i _ hi => ?_)
    have : i - l ∉ Sb := fun hm => hi (Finset.mem_image.2 ⟨i - l, hm, by ring⟩)
    rw [DFinsupp.notMem_support_iff.1 this, ZeroMemClass.coe_zero, map_zero]
  have hsum : ∑ i ∈ s, algebraMap K' K'' (α i - hh * β (i - l)) * T ^ i = 0 := by
    have e2 : ∀ i ∈ s, algebraMap K' K'' (α i - hh * β (i - l)) * T ^ i =
        ι (decompose 𝒜 a0 i) - (algebraMap K' K'' hh * T ^ l) * ι (decompose 𝒜 b0 (i - l)) := by
      intro i _
      rw [hα i, hβ (i - l), map_sub, map_mul]
      have : T ^ i = T ^ l * T ^ (i - l) := by rw [← zpow_add₀ hT0]; congr 1; ring
      rw [this]; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ha, ← hb, h, sub_self]
  by_cases hs : l + j ∈ s
  · have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.laurent_coefficients_eq_zero hT s _ hsum (l + j) hs
    rw [sub_eq_zero, show l + j - l = j by ring] at hc
    rw [hα, hβ, hc, map_mul, zpow_add₀ hT0]
    ring
  · have h1 : l + j ∉ Sa := fun hm => hs (Finset.mem_union_left _ hm)
    have h2 : j ∉ Sb := fun hm => hs (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hm, rfl⟩))
    rw [DFinsupp.notMem_support_iff.1 h1, DFinsupp.notMem_support_iff.1 h2]
    simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.HomogeneousComponents
