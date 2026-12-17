import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
universe u

namespace Desingularization.FunctorialResolution.NormalizedChartGluing

open Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma subalgebra_smul_eq_mul {R : Subalgebra A K} (r : R) (x : K) : r • x = (r : K) * x := by
  rw [Subalgebra.smul_def, smul_eq_mul]

lemma mul_mem_span_of_mem {R : Subalgebra A K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Submodule.span R S) :
    a * x ∈ Submodule.span R S := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx
  rwa [subalgebra_smul_eq_mul] at h

lemma span_subset_span_of_le {R R' : Subalgebra A K} (h : R ≤ R') (S : Set K) :
    (Submodule.span R S : Set K) ⊆ Submodule.span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [SetLike.mem_coe, subalgebra_smul_eq_mul]
    exact mul_mem_span_of_mem (h r.2) hy

lemma span_eq_span_of_le {R R' : Subalgebra A K} (h : R ≤ R') {S S' : Set K}
    (hS : Submodule.span R S = Submodule.span R S') : Submodule.span R' S = Submodule.span R' S' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    have hs' : s ∈ Submodule.span R S' := by
      rw [← hS]
      exact Submodule.subset_span hs
    exact span_subset_span_of_le h S' hs'
  · rw [Submodule.span_le]
    intro s hs
    have hs' : s ∈ Submodule.span R S := by
      rw [hS]
      exact Submodule.subset_span hs
    exact span_subset_span_of_le h S hs'

lemma span_subset_of_subset {R : Subalgebra A K} {S : Set K} (hS : S ⊆ R) : (Submodule.span R S : Set K) ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [SetLike.mem_coe, subalgebra_smul_eq_mul]
    exact R.mul_mem r.2 hy

lemma denominatorAlgebra_mono_of_dvd (R₀ : Subalgebra A K) {d d' c : K} (hd : d ∈ R₀) (hd' : d' ∈ R₀) (hc : c ∈ R₀)
    (h : d' = d * c) : awaySubalgebra R₀ hd ≤ awaySubalgebra R₀ hd' := by
  intro y hy
  obtain ⟨n, hn⟩ := (mem_awaySubalgebra hd).1 hy
  refine (mem_awaySubalgebra hd').2 ⟨n, ?_⟩
  rw [h, mul_pow, mul_comm (d ^ n), mul_assoc]
  exact R₀.mul_mem (R₀.pow_mem hc n) hn

lemma denominatorAlgebra_mul_le (R₀ : Subalgebra A K) {u v : K} (hu : u ∈ R₀) (hv : v ∈ R₀) :
    awaySubalgebra R₀ (R₀.mul_mem hu hv) ≤ awaySubalgebra (awaySubalgebra R₀ hv) (le_awaySubalgebra R₀ hv hu) := by
  intro y hy
  obtain ⟨n, hn⟩ := (mem_awaySubalgebra _).1 hy
  refine (mem_awaySubalgebra _).2 ⟨n, (mem_awaySubalgebra hv).2 ⟨n, ?_⟩⟩
  rw [← mul_assoc, ← mul_pow, mul_comm v u]
  exact hn

lemma exists_pow_mul_mem_span {R₀ : Subalgebra A K} {v : K} (hv : v ∈ R₀) {S : Set K} {z : K}
    (hz : z ∈ Submodule.span (awaySubalgebra R₀ hv) S) : ∃ M : ℕ, v ^ M * z ∈ Submodule.span R₀ S := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨0, by simpa using Submodule.subset_span hy⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨M, hM⟩ := hy
    obtain ⟨N, hN⟩ := hz
    refine ⟨M + N, ?_⟩
    have e : v ^ (M + N) * (y + z) = v ^ N * (v ^ M * y) + v ^ M * (v ^ N * z) := by ring
    rw [e]
    exact Submodule.add_mem _ (mul_mem_span_of_mem (R₀.pow_mem hv N) hM)
      (mul_mem_span_of_mem (R₀.pow_mem hv M) hN)
  | smul r y _ hy =>
    obtain ⟨M, hM⟩ := hy
    obtain ⟨n, hn⟩ := (mem_awaySubalgebra hv).1 r.2
    refine ⟨n + M, ?_⟩
    rw [subalgebra_smul_eq_mul]
    have e : v ^ (n + M) * ((r : K) * y) = (v ^ n * r) * (v ^ M * y) := by ring
    rw [e]
    exact mul_mem_span_of_mem hn hM

lemma mem_of_pow_mul_mem_of_span_eq_top {R₀ : Subalgebra A K} {ι : Type*} (v : ι → R₀) (hv : Ideal.span (Set.range v) = ⊤)
    (N : Submodule R₀ K) (z : K) (h : ∀ i, ∃ M : ℕ, (v i : K) ^ M * z ∈ N) : z ∈ N := by
  let I : Ideal R₀ := N.comap (LinearMap.toSpanSingleton R₀ K z)
  have hmem : ∀ r : R₀, r ∈ I ↔ (r : K) * z ∈ N := fun r => by
    simp only [I, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, subalgebra_smul_eq_mul]
  have hI : I = ⊤ := by
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hv, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨M, hM⟩ := h i
    refine ⟨M, (hmem _).2 ?_⟩
    simpa using hM
  have h1 : (1 : R₀) ∈ I := by
    rw [hI]
    exact Submodule.mem_top
  simpa using (hmem 1).1 h1

lemma span_eq_top_of_sum_mul_eq_one {R₀ : Subalgebra A K} {r : ℕ} (v : Fin r → K) (hv : ∀ β, v β ∈ R₀) (a : Fin r → K)
    (ha : ∀ β, a β ∈ R₀) (h : ∑ β, a β * v β = 1) :
    Ideal.span (Set.range (fun β => (⟨v β, hv β⟩ : R₀))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have e : (1 : R₀) = ∑ β, (⟨a β, ha β⟩ : R₀) * ⟨v β, hv β⟩ := by
    apply Subtype.ext
    push_cast
    exact h.symm
  rw [e]
  exact Ideal.sum_mem _ (fun β _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩))

noncomputable abbrev chartAlgebra {mc : ℕ} (cc : Fin mc → A) (b : A) : Subalgebra A K :=
  relIntegralClosure (Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)))

noncomputable def ratio (b b₀ : A) : K := algebraMap A K b * Ring.inverse (algebraMap A K b₀)

variable {mc : ℕ} (cc : Fin mc → A)

lemma generator_mul_inverse_mem_chartAlgebra (b : A) (j : Fin mc) : algebraMap A K (cc j) * Ring.inverse (algebraMap A K b) ∈ chartAlgebra (K := K) cc b := by
  exact le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc j), ⟨j, rfl⟩, rfl⟩))

lemma ratio_mem_chartAlgebra {b : A} (hb : b ∈ Ideal.span (Set.range cc)) (b₀ : A) : ratio (K := K) b b₀ ∈ chartAlgebra (K := K) cc b₀ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
  show algebraMap A K b * Ring.inverse (algebraMap A K b₀) ∈ chartAlgebra (K := K) cc b₀
  rw [← hc, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ (fun j _ => ?_)
  rw [map_mul, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (generator_mul_inverse_mem_chartAlgebra cc b₀ j)

lemma ratio_mul_ratio {b b₀ : A} (hb : IsUnit (algebraMap A K b)) (hb₀ : IsUnit (algebraMap A K b₀)) :
    ratio (K := K) b b₀ * ratio b₀ b = 1 := by
  unfold ratio
  calc _ = (algebraMap A K b * Ring.inverse (algebraMap A K b)) *
        (algebraMap A K b₀ * Ring.inverse (algebraMap A K b₀)) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel _ hb, Ring.mul_inverse_cancel _ hb₀, one_mul]

lemma mem_chartAlgebra_of_isIntegral (b : A) : ∀ x : K, IsIntegral (chartAlgebra (K := K) cc b) x → x ∈ chartAlgebra (K := K) cc b := by
  intro x hx
  exact mem_relIntegralClosure_of_isIntegral (Set.Subset.refl _) hx

lemma chartAlgebra_le_denominatorAlgebra {b b₀ : A} (hb : b ∈ Ideal.span (Set.range cc)) (hbu : IsUnit (algebraMap A K b)) :
    chartAlgebra (K := K) cc b ≤ awaySubalgebra (chartAlgebra cc b₀) (ratio_mem_chartAlgebra cc hb b₀) := by
  refine relIntegralClosure_le_awaySubalgebra _ _ _ (mem_chartAlgebra_of_isIntegral cc b₀) ?_
  rw [Algebra.adjoin_le_iff]
  rintro x (⟨a, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
  · exact le_awaySubalgebra _ _ (Subalgebra.algebraMap_mem _ a)
  · refine (mem_awaySubalgebra _).2 ⟨1, ?_⟩
    have e : ratio (K := K) b b₀ ^ 1 * ((algebraMap A K ∘ cc) j * Ring.inverse (algebraMap A K b)) =
        algebraMap A K (cc j) * Ring.inverse (algebraMap A K b₀) *
          (algebraMap A K b * Ring.inverse (algebraMap A K b)) := by
      simp only [ratio, pow_one, Function.comp_apply]
      ring
    rw [e, Ring.mul_inverse_cancel _ hbu, mul_one]
    exact generator_mul_inverse_mem_chartAlgebra cc b₀ j

lemma adjoin_union_chartAlgebra_eq_denominatorAlgebra {b b₀ : A} (hb : b ∈ Ideal.span (Set.range cc)) (hb₀ : b₀ ∈ Ideal.span (Set.range cc))
    (hbu : IsUnit (algebraMap A K b)) (hb₀u : IsUnit (algebraMap A K b₀)) :
    Algebra.adjoin A ((chartAlgebra (K := K) cc b₀ : Set K) ∪ (chartAlgebra (K := K) cc b : Set K)) = awaySubalgebra (chartAlgebra cc b₀) (ratio_mem_chartAlgebra cc hb b₀) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact le_awaySubalgebra _ _ hx
    · exact chartAlgebra_le_denominatorAlgebra (b₀ := b₀) cc hb hbu hx
  · intro y hy
    obtain ⟨n, hn⟩ := (mem_awaySubalgebra _).1 hy
    have hr : ratio (K := K) b₀ b ∈ chartAlgebra (K := K) cc b := ratio_mem_chartAlgebra cc hb₀ b
    have e : ratio (K := K) b₀ b ^ n * (ratio (K := K) b b₀ ^ n * y) = y := by
      rw [← mul_assoc, ← mul_pow, mul_comm (ratio (K := K) b₀ b), ratio_mul_ratio hbu hb₀u, one_pow,
        one_mul]
    have key : ratio (K := K) b₀ b ^ n * (ratio (K := K) b b₀ ^ n * y) ∈
        Algebra.adjoin A ((chartAlgebra (K := K) cc b₀ : Set K) ∪ (chartAlgebra (K := K) cc b : Set K)) :=
      Subalgebra.mul_mem _
        (Subalgebra.pow_mem (Algebra.adjoin A _) (Algebra.subset_adjoin (Set.mem_union_right _ hr)) n)
        (Algebra.subset_adjoin (Set.mem_union_left _ hn))
    rwa [e] at key

lemma coe_mem_nonZeroDivisors_of_mem [IsLocalization (nonZeroDivisors A) K] (R : Subalgebra A K) {x : R}
    (hx : x ∈ nonZeroDivisors R) : (x : K) ∈ nonZeroDivisors K := by
  rw [mem_nonZeroDivisors_iff_right] at hx ⊢
  intro y hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
  have hspec := IsLocalization.mk'_spec K a s
  have hu : IsUnit (algebraMap A K s) := IsLocalization.map_units K s
  have ha : algebraMap A R a * x = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← hspec, mul_right_comm, hy, zero_mul]
    rfl
  have ha0 : (algebraMap A K a) = 0 := by
    have h0 := congrArg (fun t : R => (t : K)) (hx _ ha)
    simpa using h0
  rw [← hspec] at ha0
  exact hu.mul_left_eq_zero.1 ha0

lemma mem_nonZeroDivisors_of_coe_mem (R : Subalgebra A K) {x : R} (hx : (x : K) ∈ nonZeroDivisors K) : x ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hx ⊢
  intro y hy
  apply Subtype.ext
  have h0 : (y : K) * x = 0 := by
    have := congrArg (fun t : R => (t : K)) hy
    simpa using this
  simpa using hx _ h0

lemma exists_mem_nonZeroDivisors_of_not_le_minimalPrimes [IsReduced A] [IsNoetherianRing A] (J : Ideal A)
    (hJ : ∀ p ∈ minimalPrimes A, ¬ J ≤ p) : ∃ x ∈ J, x ∈ nonZeroDivisors A := by
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hnot : ¬ ((J : Set A) ⊆ ⋃ p ∈ minimalPrimes A, ((fun q : Ideal A => q) p : Set A)) := by
    rw [Ideal.subset_union_prime_finite hfin ⊥ ⊥ (fun p hp _ _ => Ideal.IsMinimalPrime.isPrime hp)]
    rintro ⟨p, hp, hle⟩
    exact hJ p hp hle
  obtain ⟨x, hxJ, hx⟩ := Set.not_subset.1 hnot
  refine ⟨x, hxJ, mem_nonZeroDivisors_of_notMem_minimalPrimes x ?_⟩
  intro p hp hxp
  exact hx (Set.mem_biUnion hp hxp)

lemma exists_mem_nonZeroDivisors_of_mul_mem [IsReduced A] [IsNoetherianRing A] (I J : Ideal A) {t : A} (ht : t ∈ I * J)
    (htn : t ∈ nonZeroDivisors A) : ∃ x ∈ J, x ∈ nonZeroDivisors A := by
  refine exists_mem_nonZeroDivisors_of_not_le_minimalPrimes J (fun p hp hle => ?_)
  have htJ : t ∈ J := Ideal.mul_le_right ht
  have htp : t ∈ (p : Set A) := hle htJ
  have hdis := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp
  exact Set.disjoint_left.1 hdis htp htn

end Desingularization.FunctorialResolution.NormalizedChartGluing
