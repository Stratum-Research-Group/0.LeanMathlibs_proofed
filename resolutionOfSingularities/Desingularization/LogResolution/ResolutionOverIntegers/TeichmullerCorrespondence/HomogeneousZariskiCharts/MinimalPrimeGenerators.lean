import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem mem_spanIn_singleton_of_isPrimeIn {R : Subalgebra Λ K} {x y : K} (hx : x ∈ R) (hy0 : y ≠ 0) (hPx : IsPrimeIn R (spanIn R {x}))
    (hPy : IsPrimeIn R (spanIn R {y})) (h : y ∈ spanIn R {x}) : x ∈ spanIn R {y} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h
  rcases hPy.2 r hr x hx (mem_spanIn_of_mem rfl) with h1 | h1
  · obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton_iff.1 h1
    exfalso
    apply hPx.1
    have hr0 : r ≠ 0 := left_ne_zero_of_mul hy0
    have hsx : s * x = 1 := by
      have : r * (s * x) = r * 1 := by rw [mul_one]; linear_combination -hse
      exact mul_left_cancel₀ hr0 this
    rw [← hsx]
    exact mem_spanIn_singleton_iff.2 ⟨s, hs, rfl⟩
  · exact h1

section
variable {A : Subalgebra Λ K} {S : Set K} {p : Ideal A} {n : ℕ} {x : Fin n → K} {e : Fin n → ℕ}

theorem exists_spanIn_idealSet_eq_of_mem_minimalPrimes (hSA : S ⊆ A) (hp : p.IsPrime)
    (hx : ∀ c, x c ∈ localizationAt A p ∧ x c ≠ 0 ∧ IsPrimeIn (localizationAt A p) (spanIn (localizationAt A p) {x c}))
    (hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ c, x c ^ e c}) {P : Ideal A}
    (hP : P ∈ (idealOfSet A S).minimalPrimes) (hPp : P ≤ p) :
    ∃ c, e c ≠ 0 ∧ spanIn (localizationAt A p) (idealSet P) = spanIn (localizationAt A p) {x c} := by
  have hPpr : P.IsPrime := hP.1.1
  have hIP : idealOfSet A S ≤ P := hP.1.2
  have hQ := isPrimeIn_spanIn_idealSet hp hPpr hPp
  have hm : ∏ c, x c ^ e c ∈ spanIn (localizationAt A p) (idealSet P) := by
    have : ∏ c, x c ^ e c ∈ spanIn (localizationAt A p) S := hJ ▸ mem_spanIn_of_mem rfl
    exact spanIn_subset_spanIn (fun s hs => mem_spanIn_of_mem (subset_idealSet_of_idealOfSet_le hSA hIP hs)) this
  obtain ⟨c, -, hc, hxc⟩ := hQ.exists_mem_of_prod_pow_mem (fun c => (hx c).1) e Finset.univ hm
  refine ⟨c, hc, Set.Subset.antisymm ?_ (spanIn_subset_spanIn (Set.singleton_subset_iff.2 hxc))⟩
  have hle := le_localizationAt A p
  have hSQ : spanIn (localizationAt A p) S ⊆ spanIn (localizationAt A p) {x c} := by
    rw [hJ]
    exact spanIn_subset_spanIn (Set.singleton_subset_iff.2 (prod_pow_mem_spanIn_singleton (fun d => (hx d).1) e hc))
  have hprime := isPrime_contractSpan hle (hx c).2.2
  have hI : idealOfSet A S ≤ contractSpan A (localizationAt A p) hle {x c} := idealOfSet_le fun a ha => hSQ (mem_spanIn_of_mem ha)
  have hCP : contractSpan A (localizationAt A p) hle {x c} ≤ P := fun a ha =>
    mem_of_mem_spanIn_localizationAt_idealSet hp hPpr hPp (spanIn_subset_spanIn (Set.singleton_subset_iff.2 hxc) ha)
  have hPC := hP.2 ⟨hprime, hI⟩ hCP
  exact spanIn_subset_spanIn (by rintro _ ⟨a, ha, rfl⟩; exact hPC ha)

theorem exists_mem_minimalPrimes_spanIn_idealSet_eq (hSA : S ⊆ A) (hp : p.IsPrime)
    (hx : ∀ c, x c ∈ localizationAt A p ∧ x c ≠ 0 ∧ IsPrimeIn (localizationAt A p) (spanIn (localizationAt A p) {x c}))
    (hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ c, x c ^ e c}) {c : Fin n} (hc : e c ≠ 0) :
    ∃ P ∈ (idealOfSet A S).minimalPrimes, P ≤ p ∧ spanIn (localizationAt A p) (idealSet P) = spanIn (localizationAt A p) {x c} := by
  have hle := le_localizationAt A p
  have hprime := isPrime_contractSpan hle (hx c).2.2
  have hSQ : spanIn (localizationAt A p) S ⊆ spanIn (localizationAt A p) {x c} := by
    rw [hJ]
    exact spanIn_subset_spanIn (Set.singleton_subset_iff.2 (prod_pow_mem_spanIn_singleton (fun d => (hx d).1) e hc))
  have hI : idealOfSet A S ≤ contractSpan A (localizationAt A p) hle {x c} := idealOfSet_le fun a ha => hSQ (mem_spanIn_of_mem ha)
  haveI := hprime
  obtain ⟨P, hP, hPC⟩ := Ideal.exists_minimalPrimes_le hI
  have hPp : P ≤ p := by
    intro a ha
    have hac : (a : K) ∈ spanIn (localizationAt A p) {x c} := hPC ha
    by_contra hap
    apply (hx c).2.2.1
    have := mul_mem_spanIn (isUnitIn_localizationAt hap).2.2 hac
    rwa [inv_mul_cancel₀ (isUnitIn_localizationAt hap).2.1] at this
  obtain ⟨c', -, he⟩ := exists_spanIn_idealSet_eq_of_mem_minimalPrimes hSA hp hx hJ hP hPp
  refine ⟨P, hP, hPp, ?_⟩
  have hsub : spanIn (localizationAt A p) {x c'} ⊆ spanIn (localizationAt A p) {x c} :=
    he ▸ spanIn_subset_spanIn (by rintro _ ⟨a, ha, rfl⟩; exact hPC ha)
  have h2 := mem_spanIn_singleton_of_isPrimeIn (hx c).1 (hx c').2.1 (hx c).2.2 (hx c').2.2 (hsub (mem_spanIn_of_mem rfl))
  rw [he]
  exact Set.Subset.antisymm hsub (spanIn_subset_spanIn (Set.singleton_subset_iff.2 h2))

theorem exists_spanIn_eq_prod_pow (hSA : S ⊆ A) (hp : p.IsPrime)
    (hx : ∀ c, x c ∈ localizationAt A p ∧ x c ≠ 0 ∧ IsPrimeIn (localizationAt A p) (spanIn (localizationAt A p) {x c}))
    (hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ c, x c ^ e c}) {r : ℕ} (P : Fin r → Ideal A)
    (hsurj : ∀ Q ∈ (idealOfSet A S).minimalPrimes, ∃ i, P i = Q) (y : Fin r → K)
    (hy : ∀ i, P i ≤ p → spanIn (localizationAt A p) (idealSet (P i)) = spanIn (localizationAt A p) {y i}) :
    ∃ β : Fin r → ℕ, spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ i, y i ^ β i} := by
  classical
  have hc : ∀ c, e c ≠ 0 → ∃ i, AssociatedIn (localizationAt A p) (x c) (y i) := by
    intro c hc
    obtain ⟨Q, hQ, hQp, hQe⟩ := exists_mem_minimalPrimes_spanIn_idealSet_eq hSA hp hx hJ hc
    obtain ⟨i, rfl⟩ := hsurj Q hQ
    exact ⟨i, associatedIn_of_spanIn_eq (hx c).2.1 (hQe.symm.trans (hy i hQp))⟩
  let ι : Fin n → Option (Fin r) := fun c => if h : e c ≠ 0 then some (hc c h).choose else none
  let E : Fin n → Fin r → ℕ := fun c i => if ι c = some i then e c else 0
  have hfac : ∀ c ∈ Finset.univ, AssociatedIn (localizationAt A p) (x c ^ e c) (∏ i, y i ^ E c i) := by
    intro c _
    by_cases h : e c ≠ 0
    · have hι : ι c = some (hc c h).choose := dif_pos h
      rw [Finset.prod_eq_single (hc c h).choose]
      · simp only [E, hι, if_true]
        exact (hc c h).choose_spec.pow _
      · intro i _ hi
        have : ¬ ι c = some i := by rw [hι]; simpa [eq_comm] using hi
        simp only [E, if_neg this, pow_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · have h0 : e c = 0 := not_not.1 h
      have : ∀ i, E c i = 0 := fun i => by simp only [E]; split_ifs <;> simp [h0]
      simp only [this, pow_zero, Finset.prod_const_one, h0]
      exact AssociatedIn.refl _ 1
  refine ⟨fun i => ∑ c, E c i, ?_⟩
  rw [hJ]
  apply AssociatedIn.spanIn_eq
  have := associatedIn_prod (localizationAt A p) Finset.univ _ _ hfac
  have e2 : ∏ c, ∏ i, y i ^ E c i = ∏ i, y i ^ ∑ c, E c i := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum _ _ _
  rw [e2] at this
  exact this

theorem exists_homogeneous_generator_spanIn_idealSet {j : ℕ} {G : TorusGrading Λ K j} (hSA : S ⊆ A) (hp : p.IsPrime)
    (hx : ∀ c, x c ∈ localizationAt A p ∧ x c ≠ 0 ∧ IsPrimeIn (localizationAt A p) (spanIn (localizationAt A p) {x c}))
    (hJ : spanIn (localizationAt A p) S = spanIn (localizationAt A p) {∏ c, x c ^ e c}) {P : Ideal A}
    (hP : P ∈ (idealOfSet A S).minimalPrimes) (hPh : IsHomogeneousIdeal G P) (hPp : P ≤ p) :
    ∃ t ∈ homogeneousElements G P, t ≠ 0 ∧ spanIn (localizationAt A p) (idealSet P) = spanIn (localizationAt A p) {t} := by
  obtain ⟨c, -, hc⟩ := exists_spanIn_idealSet_eq_of_mem_minimalPrimes hSA hp hx hJ hP hPp
  have hH : spanIn (localizationAt A p) (homogeneousElements G P) = spanIn (localizationAt A p) (idealSet P) := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn fun _ h => mem_spanIn_of_mem h.1
    · exact spanIn_subset_spanIn (by rintro _ ⟨a, ha, rfl⟩; exact AwayLocalization.spanIn_mono (le_localizationAt A p) _ (hPh a ha))
  obtain ⟨t, ht, ht0, hte⟩ := AwayLocalization.exists_generator_mem_of_spanIn_eq_singleton (NormalAffineChart.isLocalSubalgebra_localizationAt hp) (hx c).2.1 (hH.trans hc)
  exact ⟨t, ht, ht0, hH.symm.trans hte⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
