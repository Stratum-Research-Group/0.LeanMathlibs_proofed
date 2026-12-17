import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DecreasingDistance
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP K p]

lemma decreases_forall (E : ℕ → IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (N : ℕ)
    (hτp : ∀ i < N, τ i ^ p ∈ E i)
    (hstep : ∀ i < N, ∀ G : Polynomial (E i), G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ i) G))
    (hrep : ∀ i < N, ∀ g ∈ E (i + 1), ∃ P : Polynomial (E i), aeval (τ i) P = g) :
    ∀ i ≤ N, ∀ g ∈ E i, IsDecreasingAt v (p := p) (E 0) τ c' i g := by
  intro i
  induction i with
  | zero =>
    intro _ g hg
    exact decreases_zero v (E 0) τ c' g hg
  | succ i ih =>
    intro hi g hg
    have hlt : i < N := by omega
    obtain ⟨P, hP⟩ := hrep i hlt g hg
    exact decreases_succ v (E 0) (E i) τ c' i (hτp i hlt) (hstep i hlt)
      (ih (by omega)) g P hP

lemma hasBasis_of [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (n : ℕ) (τ : ℕ → K) (c' : ℝ≥0) (g : K)
    (hd : IsDecreasingAt v (p := p) (localField (k := k) p) τ c' n g) :
    ∃ a : (Fin n → Fin p) → K, g = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i : Fin n => τ i) I * a I ^ p ∧
      ∀ I, v (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i : Fin n => τ i) I * a I ^ p) ≤ c' ^ (n * (p - 1)) * v g := by
  classical
  obtain ⟨ι, _, J, b, hb, hJ, hsum, hbd⟩ := hd
  let κ : ι → (Fin n → Fin p) := fun t i => ⟨J t i, hJ t i⟩
  have hmon : ∀ t, ∏ j ∈ Finset.range n, τ j ^ J t j = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i : Fin n => τ i) (κ t) := by
    intro t
    rw [Finset.prod_range]
    rfl
  let s : (Fin n → Fin p) → K := fun I => ∑ t ∈ Finset.univ.filter (fun t => κ t = I), b t
  have hs : ∀ I, s I ∈ localField (k := k) p := fun I => sum_mem fun t _ => hb t
  choose a ha using fun I => (mem_pow_char_subfield (k := k) p (s I)).1 (hs I)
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

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
