import Desingularization.SemistableReduction.PolydiscInvariance.NormalizationIntegrality
open scoped BigOperators
open Polynomial
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isNormal_away (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsNormal R) {j : K} (hj : j ∈ R) (hj0 : j ≠ 0) :
    IsNormal (away R j) := by
  intro x hx
  obtain ⟨H, ⟨m, rfl⟩, hH⟩ := exists_isIntegral_mul_of_denominators (P := fun H => ∃ m : ℕ, H = j ^ m) ⟨0, by simp⟩
    (fun a b ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn, pow_add]⟩)
    (B' := R) (fun a ⟨m, hm⟩ => hm ▸ R.pow_mem hj m)
    (fun c hc => by obtain ⟨n, hn⟩ := (hB.mem_away hj hj0).1 hc; exact ⟨j ^ n, ⟨n, rfl⟩, hn⟩) hx
  exact (hB.mem_away hj hj0).2 ⟨m, hR _ hH⟩

theorem adjoin_div_le_away {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) (j : K) :
    Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T) ≤ away R j := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · show t / j ∈ away R j
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hT ht)))
      (Algebra.subset_adjoin (Or.inr rfl))

theorem normalizedBlowupChart_le_away (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsNormal R) {T : Set K} (hT : T ⊆ R) {j : K}
    (hj : j ∈ R) (hj0 : j ≠ 0) : normalizedBlowupChart R T j ≤ away R j :=
  normalization_le (adjoin_div_le_away hT j) (isNormal_away hB hR hj hj0)

theorem exists_pow_mul_pow_mem_of_isIntegral {B R₀ : Subalgebra k K} (hRB : R₀ ≤ B) {g j : K} (hg : IsIntegral B g)
    (hpow : ∀ n : ℕ, ∃ m : ℕ, j ^ m * g ^ n ∈ R₀) (hj : j ∈ R₀) : ∃ M : ℕ, ∀ n : ℕ, j ^ M * g ^ n ∈ B := by
  obtain ⟨p, hm, hp⟩ := hg
  obtain ⟨H, ⟨M, rfl⟩, hH⟩ := exists_mul_mem_forall_le (P := fun H => ∃ m : ℕ, H = j ^ m)
    (fun a b ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn, pow_add]⟩)
    (B' := R₀) (fun a ⟨m, hm⟩ => hm ▸ R₀.pow_mem hj m) (fun i => g ^ i)
    (fun i => by obtain ⟨m, hm⟩ := hpow i; exact ⟨j ^ m, ⟨m, rfl⟩, hm⟩) p.natDegree
  refine ⟨M, fun n => ?_⟩
  have hp1 : p ≠ 1 := by rintro rfl; simp at hp
  have hgn : g ^ n = Polynomial.aeval g ((X ^ n : Polynomial B) %ₘ p) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root hp]; simp
  have hlt := Polynomial.natDegree_modByMonic_lt ((X ^ n : Polynomial B)) hm hp1
  rw [hgn, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine B.sum_mem fun i hi => ?_
  have hi' : i ≤ p.natDegree := by
    have := Finset.mem_range.1 hi; omega
  rw [Algebra.smul_def, mul_left_comm]
  exact B.mul_mem (((X ^ n : Polynomial B) %ₘ p).coeff i).2 (hRB (hH i hi'))

theorem apply_le_one_of_isIntegral (w : Desingularization.LogRegularModels.SeminormPoint k K) {B : Subalgebra k K} (hBw : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1) {x : K}
    (hxR : x ∈ w.R) (hx : IsIntegral B x) : w.v x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra hlt
  push Not at hlt
  set d := p.natDegree with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this] at hp; simp at hp
  have hsum : Polynomial.aeval x p = (∑ i ∈ Finset.range d, ((p.coeff i : B) : K) * x ^ i) + x ^ d := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hd, hm.coeff_natDegree]
    simp [Algebra.smul_def]
  set S := ∑ i ∈ Finset.range d, ((p.coeff i : B) : K) * x ^ i with hS
  have hSR : S ∈ w.R := w.R.sum_mem fun i _ => w.R.mul_mem (hBw _ (p.coeff i).2).1 (w.R.pow_mem hxR i)
  have hv1 : 0 ≤ w.v x := w.nonneg x
  have hSle : w.v S ≤ w.v x ^ (d - 1) := by
    refine apply_sum_le w _ _ (pow_nonneg hv1 _) fun i hi => ⟨w.R.mul_mem (hBw _ (p.coeff i).2).1 (w.R.pow_mem hxR i), ?_⟩
    rw [w.mul _ (hBw _ (p.coeff i).2).1 _ (w.R.pow_mem hxR i), apply_pow w hxR]
    have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
    calc w.v ((p.coeff i : B) : K) * w.v x ^ i ≤ 1 * w.v x ^ (d - 1) :=
          mul_le_mul (hBw _ (p.coeff i).2).2 (pow_le_pow_right₀ hlt.le hi') (pow_nonneg hv1 _) zero_le_one
      _ = w.v x ^ (d - 1) := one_mul _
  have hxd : x ^ d = (-1) * S := by
    have : S + x ^ d = 0 := by rw [← hsum]; exact hp
    linear_combination this
  have hneg : (-1 : K) ∈ w.R := w.R.neg_mem w.R.one_mem
  have : w.v x ^ d ≤ w.v x ^ (d - 1) := by
    rw [← apply_pow w hxR, hxd, w.mul _ hneg _ hSR]
    calc w.v (-1) * w.v S ≤ 1 * w.v S := mul_le_mul_of_nonneg_right (apply_neg_one_le_one w) (w.nonneg _)
      _ ≤ w.v x ^ (d - 1) := by rw [one_mul]; exact hSle
  have h2 : w.v x ^ (d - 1) < w.v x ^ d := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radical_singleton_iff {R : Subalgebra k K} {f g : K} :
    f ∈ Desingularization.LogRegularModels.radical R {g} ↔ f ∈ R ∧ ∃ (n : ℕ) (r : K), r ∈ R ∧ f ^ n = r * g := by
  unfold Desingularization.LogRegularModels.radical
  simp only [Set.mem_setOf_eq, mem_spanIn_singleton_iff]

theorem mem_radical_singleton_trans {R : Subalgebra k K} {p q m : K} (h1 : p ∈ Desingularization.LogRegularModels.radical R {q}) (h2 : q ∈ Desingularization.LogRegularModels.radical R {m}) :
    p ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hp, a, r, hr, ha⟩ := mem_radical_singleton_iff.1 h1
  obtain ⟨_, b, r', hr', hb⟩ := mem_radical_singleton_iff.1 h2
  refine mem_radical_singleton_iff.2 ⟨hp, a * b, r ^ b * r', R.mul_mem (R.pow_mem hr b) hr', ?_⟩
  rw [pow_mul, ha, mul_pow, hb, mul_assoc]

theorem self_mem_radical_singleton {R : Subalgebra k K} {p : K} (hp : p ∈ R) : p ∈ Desingularization.LogRegularModels.radical R {p} :=
  mem_radical_singleton_iff.2 ⟨hp, 1, 1, R.one_mem, by simp⟩

theorem spanIn_singleton_subset_radical_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    Desingularization.LogRegularModels.spanIn R {p} ⊆ Desingularization.LogRegularModels.radical R {m} ↔ p ∈ Desingularization.LogRegularModels.radical R {m} := by
  constructor
  · intro h; exact h (mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    obtain ⟨_, n, r', hr', hn⟩ := mem_radical_singleton_iff.1 h
    exact mem_radical_singleton_iff.2 ⟨R.mul_mem hr hp, n, r ^ n * r', R.mul_mem (R.pow_mem hr n) hr',
      by rw [mul_pow, hn, mul_assoc]⟩

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem mem_monomials_principalIdeal_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R ↔ m ∈ R ∧ m ≠ 0 ∧ p ∈ Desingularization.LogRegularModels.radical R {m} := by
  unfold Desingularization.LogRegularModels.monomials principalIdeal
  simp only [Set.mem_setOf_eq]
  rw [spanIn_singleton_subset_radical_iff hp]

theorem mem_monomials_principalIdeal_congr {R : Subalgebra k K} {p q m : K} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ∈ Desingularization.LogRegularModels.radical R {q})
    (hqp : q ∈ Desingularization.LogRegularModels.radical R {p}) : m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal q) R := by
  rw [mem_monomials_principalIdeal_iff hp, mem_monomials_principalIdeal_iff hq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mem_radical_singleton_trans hqp h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mem_radical_singleton_trans hpq h3⟩

theorem mem_radical_singleton_of_radical_eq {R : Subalgebra k K} {p q : K} (hp : p ∈ R) (hq : q ∈ R)
    (h : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {p}) = Desingularization.LogRegularModels.radical R {q}) : p ∈ Desingularization.LogRegularModels.radical R {q} ∧ q ∈ Desingularization.LogRegularModels.radical R {p} := by
  rw [radical_spanIn] at h
  exact ⟨h ▸ self_mem_radical_singleton hp, h.symm ▸ self_mem_radical_singleton hq⟩

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
