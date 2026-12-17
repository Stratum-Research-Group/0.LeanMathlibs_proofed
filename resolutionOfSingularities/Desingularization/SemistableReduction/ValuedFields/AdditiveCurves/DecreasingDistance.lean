import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DistanceToField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP K p]

def IsDecreasingAt (E0 : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (i : ℕ) (g : K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (J : ι → ℕ → ℕ) (b : ι → K), (∀ t, b t ∈ E0) ∧ (∀ t j, J t j < p) ∧
    g = ∑ t, (∏ j ∈ Finset.range i, τ j ^ J t j) * b t ∧
    ∀ t, v ((∏ j ∈ Finset.range i, τ j ^ J t j) * b t) ≤ c' ^ (i * (p - 1)) * v g

lemma decreases_zero (E0 : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (g : K) (hg : g ∈ E0) :
    IsDecreasingAt v (p := p) E0 τ c' 0 g :=
  ⟨Unit, inferInstance, fun _ _ => 0, fun _ => g, fun _ => hg,
    fun _ _ => (Fact.out : p.Prime).pos, by simp, fun _ => by simp⟩

lemma decreases_succ (E0 Ei : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (i : ℕ)
    (hτp : τ i ^ p ∈ Ei)
    (hstep : ∀ G : Polynomial Ei, G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ i) G))
    (IH : ∀ g ∈ Ei, IsDecreasingAt v (p := p) E0 τ c' i g) (g : K) (P : Polynomial Ei)
    (hP : aeval (τ i) P = g) : IsDecreasingAt v (p := p) E0 τ c' (i + 1) g := by
  classical
  have hp := (Fact.out : p.Prime)
  set Q : Polynomial Ei := X ^ p - C ⟨τ i ^ p, hτp⟩
  have hQm : Q.Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hQdeg : Q.natDegree = p := natDegree_X_pow_sub_C _
  have hQ0 : aeval (τ i) Q = 0 := by simp [Q]
  set G := P %ₘ Q
  have hGdeg : G.natDegree < p := by
    rw [← hQdeg]; exact natDegree_modByMonic_lt P hQm (by
      intro h; have := congrArg natDegree h; rw [hQdeg, natDegree_one] at this
      exact hp.ne_zero this)
  have hG : aeval (τ i) G = g := by rw [aeval_modByMonic_eq_self_of_root hQ0, hP]
  have hsum : g = ∑ j ∈ Finset.range p, (G.coeff j : K) * τ i ^ j := by
    rw [← hG, aeval_eq_sum_range' hGdeg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  have hdec : ∀ j : Fin p, IsDecreasingAt v (p := p) E0 τ c' i (G.coeff j : K) :=
    fun j => IH _ (G.coeff j).2
  choose ι inst J b hb hJ hsumj hbd using hdec
  refine ⟨Σ j : Fin p, ι j, inferInstance, fun x => Function.update (J x.1 x.2) i x.1,
    fun x => b x.1 x.2, fun x => hb _ _, ?_, ?_, ?_⟩
  · rintro ⟨j, t⟩ l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl, hJ]
  · have hprod : ∀ (j : Fin p) (t : ι j), ∏ l ∈ Finset.range (i + 1),
        τ l ^ Function.update (J j t) i j l =
        (∏ l ∈ Finset.range i, τ l ^ J j t l) * τ i ^ (j : ℕ) := by
      intro j t
      rw [Finset.prod_range_succ, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.mem_range.mp hl).ne]
    rw [hsum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsumj j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hprod]; ring
  · rintro ⟨j, t⟩
    have hprod : ∏ l ∈ Finset.range (i + 1), τ l ^ Function.update (J j t) i j l =
        (∏ l ∈ Finset.range i, τ l ^ J j t l) * τ i ^ (j : ℕ) := by
      rw [Finset.prod_range_succ, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.mem_range.mp hl).ne]
    simp only
    rw [hprod]
    have h1 := hbd j t
    have h2 := hstep G hGdeg j
    rw [hG] at h2
    calc v ((∏ l ∈ Finset.range i, τ l ^ J j t l) * τ i ^ (j : ℕ) * b j t)
        = v ((∏ l ∈ Finset.range i, τ l ^ J j t l) * b j t) * v (τ i) ^ (j : ℕ) := by
          rw [map_mul, map_mul, map_mul, map_pow]; ring
      _ ≤ c' ^ (i * (p - 1)) * v (G.coeff j : K) * v (τ i) ^ (j : ℕ) := by gcongr
      _ ≤ c' ^ (i * (p - 1)) * (c' ^ (p - 1) * v g) := by rw [mul_assoc]; gcongr
      _ = c' ^ ((i + 1) * (p - 1)) * v g := by rw [add_mul, one_mul, pow_add]; ring

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
