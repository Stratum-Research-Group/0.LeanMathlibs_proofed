import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TowerDecomposition
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP K p]

lemma hasTowerDecomposition_of_le (E : ℕ → IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (N : ℕ)
    (hτp : ∀ i < N, τ i ^ p ∈ E i)
    (hstep : ∀ i < N, ∀ G : Polynomial (E i), G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ i) G))
    (hrep : ∀ i < N, ∀ g ∈ E (i + 1), ∃ P : Polynomial (E i), aeval (τ i) P = g) :
    ∀ i ≤ N, ∀ g ∈ E i, HasTowerDecomposition v (p := p) (E 0) τ c' i g := by
  intro i
  induction i with
  | zero =>
    intro _ g hg
    exact hasTowerDecomposition_zero v (E 0) τ c' g hg
  | succ i ih =>
    intro hi g hg
    obtain ⟨P, hP⟩ := hrep i (by omega) g hg
    exact hasTowerDecomposition_succ v (E 0) (E i) τ c' i (hτp i (by omega)) (hstep i (by omega))
      (ih (by omega)) g P hP

lemma exists_sum_basisMonomial_of_hasTowerDecomposition [Desingularization.PerfectBaseField k] (n : ℕ) (τ : ℕ → K) (c' : ℝ≥0) (g : K)
    (hd : HasTowerDecomposition v (p := p) (pthPowers (k := k) p) τ c' n g) :
    ∃ a : (Fin n → Fin p) → K, g = ∑ I, basisMonomial (fun i : Fin n => τ i) I * a I ^ p ∧
      ∀ I, v (basisMonomial (fun i : Fin n => τ i) I * a I ^ p) ≤ c' ^ (n * (p - 1)) * v g := by
  classical
  obtain ⟨ι, _, J, b, hb, hJ, hsum, hbd⟩ := hd
  let κ : ι → (Fin n → Fin p) := fun t i => ⟨J t i, hJ t i⟩
  have hmon : ∀ t, ∏ j ∈ Finset.range n, τ j ^ J t j = basisMonomial (fun i : Fin n => τ i) (κ t) := by
    intro t
    rw [Finset.prod_range]
    rfl
  let s : (Fin n → Fin p) → K := fun I => ∑ t ∈ Finset.univ.filter (fun t => κ t = I), b t
  have hs : ∀ I, s I ∈ pthPowers (k := k) p := fun I => sum_mem fun t _ => hb t
  choose a ha using fun I => (mem_pthPowers_iff (k := k) p (s I)).1 (hs I)
  refine ⟨a, ?_, fun I => ?_⟩
  · rw [hsum]
    simp only [hmon, ha, s, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ κ]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  · rw [ha, Finset.mul_sum]
    apply Valuation.map_sum_le
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2, ← hmon]
    exact hbd t

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis
