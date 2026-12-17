import Mathlib

namespace Foliation.Curves.GlobalStep

universe u

section
variable {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]

theorem exists_finset_gcd_dvd_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → R) :
    ∃ d : R, (∀ i ∈ s, d ∣ u i) ∧ ∀ x α : R, (∀ i ∈ s, x ∣ α * u i) → x ∣ α * d := by
  refine Finset.induction_on s ?_ ?_
  · exact ⟨0, by simp, fun x α _ => by simp⟩
  · intro j s _ ih
    obtain ⟨d, hd, hx⟩ := ih
    refine ⟨gcd (u j) d, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact gcd_dvd_left _ _
      · exact (gcd_dvd_right _ _).trans (hd i hi)
    · intro x α h
      have h1 : x ∣ α * u j := h j (Finset.mem_insert_self _ _)
      have h2 : x ∣ α * d := hx x α (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact (dvd_gcd h1 h2).trans (gcd_mul_left' α (u j) d).dvd
end

theorem exists_generator_of_uniqueFactorization {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
    [UniqueFactorizationMonoid R] (hfr : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    (T : Finset K) (y : K → K) (hy : ∃ t ∈ T, y t ≠ 0) :
    ∃ l0 : K, l0 ≠ 0 ∧ (∀ t ∈ T, l0 * y t ∈ R) ∧
      ∀ c : K, (∀ t ∈ T, c * (l0 * y t) ∈ R) → c ∈ R := by
  classical
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  have hfr' := hfr
  choose a ha b hb hb0 hab using hfr'
  set v : K := ∏ x ∈ T, b (y x) with hv
  have hv0 : v ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => hb0 (y x))
  have huR : ∀ t, a (y t) * ∏ x ∈ T.erase t, b (y x) ∈ R := fun t =>
    R.mul_mem (ha _) (Subalgebra.prod_mem R (fun x _ => hb (y x)))
  let u : K → R := fun t => ⟨a (y t) * ∏ x ∈ T.erase t, b (y x), huR t⟩
  have hu : ∀ t ∈ T, ((u t : R) : K) = y t * v := by
    intro t ht
    have hb0t := hb0 (y t)
    show a (y t) * ∏ x ∈ T.erase t, b (y x) = y t * v
    have key : y t * b (y t) = a (y t) := (eq_div_iff hb0t).1 (hab (y t))
    rw [hv, ← Finset.mul_prod_erase T (fun x => b (y x)) ht, ← key]
    ring
  obtain ⟨d, hdu, hdx⟩ := exists_finset_gcd_dvd_mul T u
  obtain ⟨t0, ht0, hy0⟩ := hy
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 := hdu t0 ht0
    rw [zero_dvd_iff] at h1
    have h2 := hu t0 ht0
    rw [h1] at h2
    simp only [ZeroMemClass.coe_zero] at h2
    exact mul_ne_zero hy0 hv0 h2.symm
  have hdK : (d : K) ≠ 0 := fun h => hd0 (Subtype.ext h)
  refine ⟨v / d, div_ne_zero hv0 hdK, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, he⟩ := hdu t ht
    have h1 : ((u t : R) : K) = (d : K) * (e : K) := by rw [he]; rfl
    rw [hu t ht] at h1
    have : v / d * y t = e := by
      field_simp
      linear_combination h1
    rw [this]; exact e.2
  · intro c hc
    obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := hfr c
    let A' : R := ⟨α, hα⟩
    let B' : R := ⟨β, hβ⟩
    have hdiv : ∀ t ∈ T, B' * d ∣ A' * u t := by
      intro t ht
      refine ⟨⟨_, hc t ht⟩, Subtype.ext ?_⟩
      show α * ((u t : R) : K) = β * (d : K) * (α / β * (v / d * y t))
      rw [hu t ht]
      field_simp
    obtain ⟨r, hr⟩ := hdx (B' * d) A' hdiv
    have hr' : A' = B' * r := by
      apply mul_right_cancel₀ hd0
      rw [hr]; ring
    have hK : α = β * (r : K) := by
      have := congrArg (fun z : R => (z : K)) hr'
      simpa [A', B'] using this
    rw [hK, mul_div_cancel_left₀ _ hβ0]
    exact r.2

end Foliation.Curves.GlobalStep
