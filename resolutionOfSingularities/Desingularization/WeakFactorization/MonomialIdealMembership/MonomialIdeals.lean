import Mathlib
namespace Desingularization.WeakFactorization.MonomialIdealMembership

universe u

variable {A : Type u} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

def monomial (y : ι → A) (e : ι → ℕ) : A := ∏ i, y i ^ e i

def monomialIdeal (y : ι → A) (B : Finset (ι → ℕ)) : Ideal A := Ideal.span (monomial y '' (B : Set (ι → ℕ)))

def IsPrimeCoordinateFamily (y : ι → A) : Prop :=
  (∀ S : Finset ι, (Ideal.span (y '' (S : Set ι))).IsPrime) ∧
    ∀ (S : Finset ι) (t : ι), t ∉ S → y t ∉ Ideal.span (y '' (S : Set ι))

def degree (e : ι → ℕ) : ℕ := ∑ i, e i

def excessDegree (B : Finset (ι → ℕ)) : ℕ := ∑ b ∈ B, (degree b - 1)

theorem monomial_add (y : ι → A) (a b : ι → ℕ) : monomial y (a + b) = monomial y a * monomial y b := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_single (y : ι → A) (s : ι) : monomial y (Pi.single s 1) = y s := by
  unfold monomial
  rw [Finset.prod_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem monomial_zero (y : ι → A) : monomial y 0 = 1 := by
  simp [monomial]

theorem sub_single_add_single (e : ι → ℕ) (s : ι) (hs : e s ≠ 0) : e - Pi.single s 1 + Pi.single s 1 = e := by
  funext i
  by_cases h : i = s
  · subst h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [h]

theorem monomial_eq_mul_sub_single (y : ι → A) (e : ι → ℕ) (s : ι) (hs : e s ≠ 0) :
    monomial y e = y s * monomial y (e - Pi.single s 1) := by
  conv_lhs => rw [← sub_single_add_single e s hs]
  rw [monomial_add, monomial_single, mul_comm]

theorem degree_sub_single (e : ι → ℕ) (s : ι) (hs : e s ≠ 0) : degree (e - Pi.single s 1) = degree e - 1 := by
  have h1 : degree e = degree (e - Pi.single s 1) + degree (Pi.single s 1 : ι → ℕ) := by
    conv_lhs => rw [← sub_single_add_single e s hs]
    simp only [degree, Pi.add_apply, Finset.sum_add_distrib]
  have h2 : degree (Pi.single s 1 : ι → ℕ) = 1 := by
    simp [degree]
  omega

theorem degree_single (s : ι) : degree (Pi.single s 1 : ι → ℕ) = 1 := by
  simp [degree]

theorem eq_zero_of_degree_eq_zero (e : ι → ℕ) (h : degree e = 0) : e = 0 := by
  unfold degree at h
  funext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

theorem exists_eq_single_of_degree_eq_one (e : ι → ℕ) (h : degree e = 1) : ∃ s, e = Pi.single s 1 := by
  have hne : e ≠ 0 := by
    rintro rfl
    simp [degree] at h
  obtain ⟨s, hs⟩ : ∃ s, e s ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  refine ⟨s, ?_⟩
  have h0 := eq_zero_of_degree_eq_zero _ (by rw [degree_sub_single e s hs, h])
  rw [← sub_single_add_single e s hs, h0, zero_add]

theorem monomialIdeal_split (y : ι → A) (B : Finset (ι → ℕ)) (s : ι) :
    monomialIdeal y B = monomialIdeal y (B.filter (fun b => b s = 0)) ⊔
      Ideal.span {y s} * monomialIdeal y ((B.filter (fun b => b s ≠ 0)).image (fun b => b - Pi.single s 1)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    by_cases hbs : b s = 0
    · apply Ideal.mem_sup_left
      apply Ideal.subset_span
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hb, hbs⟩), rfl⟩
    · apply Ideal.mem_sup_right
      rw [monomial_eq_mul_sub_single y b s hbs]
      apply Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      apply Ideal.subset_span
      exact ⟨b - Pi.single s 1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, by simp [Finset.mem_coe.mp hb, hbs], rfl⟩), rfl⟩
  · refine sup_le ?_ ?_
    · apply Ideal.span_mono
      apply Set.image_mono
      intro b hb
      exact Finset.mem_coe.mpr (Finset.mem_of_mem_filter b (Finset.mem_coe.mp hb))
    · unfold monomialIdeal
      rw [Ideal.span_mul_span']
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ha, t, ⟨c, hc, rfl⟩, rfl⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      rw [Finset.mem_filter] at hb
      show y s * monomial y (b - Pi.single s 1) ∈ _
      rw [← monomial_eq_mul_sub_single y b s hb.2]
      exact Ideal.subset_span ⟨b, Finset.mem_coe.mpr hb.1, rfl⟩

end Desingularization.WeakFactorization.MonomialIdealMembership
