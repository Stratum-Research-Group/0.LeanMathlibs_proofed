import Desingularization.SemistableReduction.LevelSubgroups.IsometricTranslation
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [Field P]

lemma coeff_sum_monomial_fin {n : ℕ} (f : Fin n → P) (i : Fin n) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).coeff i = f i := by
  classical
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_monomial_apply, if_neg (fun h => hj (Fin.ext h))]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma coeff_sum_monomial_fin_mem {n : ℕ} (f : Fin n → P) (A : Subfield P) (hf : ∀ j, f j ∈ A) (i : ℕ) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).coeff i ∈ A := by
  rw [Polynomial.finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs
  · exact hf j
  · exact zero_mem _

lemma eval_sum_monomial_fin {n : ℕ} (f : Fin n → P) (z : P) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).eval z = ∑ j, f j * z ^ (j : ℕ) := by
  simp [Polynomial.eval_finsetSum]

end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_coeff_mul_pow_le_norm_double_sum {N : Set P} {t t'' lam : P} (ht : IsGaussPointOver k N t)
    (ht'' : IsGaussPointOver k (N ∪ {t}) t'') (hlam : lam ∈ N) {n : ℕ} (c : Fin n → Fin n → P)
    (hc : ∀ m l, c m l ∈ N) (m l : Fin n) :
    ‖c m l‖ * ‖lam‖ ^ ((m : ℕ) + l) ≤
      ‖∑ m', ∑ l', c m' l' * (lam * t) ^ (m' : ℕ) * (lam * t'') ^ (l' : ℕ)‖ := by
  set A := IntermediateField.adjoin k (N ∪ {t})
  set A₀ := IntermediateField.adjoin k N
  let e : Fin n → P := fun l' => ∑ m', c m' l' * lam ^ ((m' : ℕ) + l') * t ^ (m' : ℕ)
  have hsum : ∑ m', ∑ l', c m' l' * (lam * t) ^ (m' : ℕ) * (lam * t'') ^ (l' : ℕ) =
      ∑ l', e l' * t'' ^ (l' : ℕ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_pow, mul_pow, pow_add]
    ring
  have hA : ∀ x ∈ N, x ∈ A := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have htA : t ∈ A := IntermediateField.subset_adjoin k _ (Or.inr rfl)
  have he : ∀ l', e l' ∈ A := fun l' =>
    sum_mem fun m' _ => mul_mem (mul_mem (hA _ (hc m' l')) (pow_mem (hA _ hlam) _)) (pow_mem htA _)
  have h1 := ht''.2 _ (coeff_sum_monomial_fin_mem e A.toSubfield he) l
  rw [coeff_sum_monomial_fin, eval_sum_monomial_fin, ← hsum] at h1
  let f : Fin n → P := fun m' => c m' l * lam ^ ((m' : ℕ) + l)
  have hf : ∀ m', f m' ∈ A₀ := fun m' =>
    mul_mem (IntermediateField.subset_adjoin k _ (hc m' l))
      (pow_mem (IntermediateField.subset_adjoin k _ hlam) _)
  have h2 := ht.2 _ (coeff_sum_monomial_fin_mem f A₀.toSubfield hf) m
  rw [coeff_sum_monomial_fin, eval_sum_monomial_fin] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq_of_le ?_ h1))
  · simp [f, norm_mul, norm_pow]
  · rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {K' N : Subfield P} {CC : Subring P}
  {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma not_exists_pointOfLift_close_of_nullArcs (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) (η : K →ₐ[k] P)
    (hnn : NullArcsHaveConstantResidue η (K' : Set P) CC) (hga : IsLiftOfGaAction K' CC D) {u : P} (hu : IsGaussPointOver k (N : Set P) u)
    (hL : ∀ g, η g ∈ CC) :
    ¬ ∃ c, c < 1 ∧ ∀ g, ‖pointOfLift hφ u hu.1.le ⟨η g, hL g⟩ - η g‖ ≤ c * ‖η g‖ := by
  rintro ⟨c, hc1, hc⟩
  have H := hnn φ₀ (fun y => ⟨⟨fun m => ⟨Subfield.mem_top _, (((hφ.1 y).1).1 m).2⟩, ((hφ.1 y).1).2⟩,
    (hφ.1 y).2⟩) hφ.2.2 ⟨c, hc1, fun y hy m hm => ?_⟩
  · obtain ⟨m, x, hm, hx1, hDx⟩ := hga.ne
    have h1 := H x hx1 m hm
    have h2 := hφ.2.1 x hx1 m
    have : ‖(D m x : P)‖ < 1 := by
      have e : (D m x : P) = PowerSeries.coeff m (φ₀ x) - (PowerSeries.coeff m (φ₀ x) - D m x) := by
        ring
      rw [e]
      exact norm_sub_lt_of_norm_lt h1 h2
    linarith
  · obtain ⟨g, hg⟩ := hy
    have hyg : y = ⟨η g, hL g⟩ := Subtype.ext hg.symm
    refine (norm_coeff_le_norm_pointOfLift_sub hφ hCN hu y m hm).trans ?_
    subst hyg
    exact hc g

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
