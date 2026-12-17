import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SingleGeneratorCharts
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev normalizedAdjoinUnit (i : K →ₐ[k] K') (C : Subalgebra k K) (u : K') : Subalgebra k K' :=
  GlobalPresentations.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {u, u⁻¹}))

abbrev adjoinElemAndUnit (i : K →ₐ[k] K') (C : Subalgebra k K) (μ u : K') : Subalgebra k K' :=
  Algebra.adjoin k (i '' (C : Set K) ∪ {μ, u, u⁻¹})

lemma isIntegral_adjoin_pow_mul {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcinv : c⁻¹ ∈ C) : IsIntegral (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})) μ := by
  have hpow : μ ^ M = (μ ^ M * i c) * i c⁻¹ := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  have hm : μ ^ M ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) := by
    have hu : μ ^ M * i c ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) :=
      Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    have hci : i c⁻¹ ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) :=
      Algebra.subset_adjoin (Or.inl ⟨_, hcinv, rfl⟩)
    have h1 := Subalgebra.mul_mem _ hu hci
    rw [← hpow] at h1
    exact h1
  exact IsIntegral.of_pow hM (isIntegral_algebraMap (x := (⟨_, hm⟩ : Algebra.adjoin k _)))

lemma normalizedAdjoinUnit_eq_normalization (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K}
    (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    normalizedAdjoinUnit i C (μ ^ M * i c) = GlobalPresentations.normalization (adjoinElemAndUnit i C μ (μ ^ M * i c)) := by
  apply le_antisymm
  · refine normalization_mono hB (Algebra.adjoin_mono ?_)
    rintro x (hx | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have hle : adjoinElemAndUnit i C μ (μ ^ M * i c) ≤ normalizedAdjoinUnit i C (μ ^ M * i c) := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | rfl | rfl | rfl)
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
      · exact Algebra.subset_adjoin (isIntegral_adjoin_pow_mul hM hc hcinv)
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
    exact normalization_le hB (isNormal_normalization hB _) hle

lemma mem_normalizedAdjoinUnit_of_pow_mul (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K}
    (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) : μ ∈ normalizedAdjoinUnit i C (μ ^ M * i c) :=
  Algebra.subset_adjoin (isIntegral_adjoin_pow_mul hM hc hcinv)

lemma mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} : u ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))

lemma inv_mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} : u⁻¹ ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))

lemma apply_mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} {x : K} (hx : x ∈ C) : i x ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩))

lemma adjoinElemAndUnit_fg {i : K →ₐ[k] K'} {C : Subalgebra k K} (hC : C.FG) (μ u : K') : (adjoinElemAndUnit i C μ u).FG := by
  classical
  obtain ⟨s, hs⟩ := hC
  refine ⟨s.image i ∪ {μ, u, u⁻¹}, ?_⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact Algebra.subset_adjoin (Or.inl ⟨y, hs ▸ Algebra.subset_adjoin hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr hx)
  · refine Algebra.adjoin_le ?_
    rintro x (⟨y, hy, rfl⟩ | hx)
    · have hy' : i y ∈ (Algebra.adjoin k (s : Set K)).map i := ⟨y, hs.symm ▸ hy, rfl⟩
      rw [AlgHom.map_adjoin] at hy'
      refine Algebra.adjoin_mono ?_ hy'
      intro z hz
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton]
      exact Or.inl hz
    · apply Algebra.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton]
      exact Or.inr hx
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
