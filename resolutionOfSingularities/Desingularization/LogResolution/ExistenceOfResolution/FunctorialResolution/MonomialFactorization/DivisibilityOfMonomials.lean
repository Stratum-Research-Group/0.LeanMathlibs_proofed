import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.DivisibilityOfMonomials
open scoped BigOperators

section

universe u

section
variable {D : Type*} [CommRing D] [IsDomain D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_pow_mul_of_dvd_pow_mul_of_prime {q : D} (hq : Prime q) :
    ∀ (k : ℕ) {m y : D}, m ∣ q ^ k * y → ∃ j ≤ k, ∃ m', m = q ^ j * m' ∧ m' ∣ y := by
  intro k
  induction k with
  | zero => intro m y h; exact ⟨0, le_rfl, m, by simp, by simpa using h⟩
  | succ k ih =>
    intro m y h
    by_cases hqm : q ∣ m
    · obtain ⟨m₁, rfl⟩ := hqm
      have h1 : m₁ ∣ q ^ k * y := by
        rw [pow_succ', mul_assoc] at h
        exact (mul_dvd_mul_iff_left hq.ne_zero).1 h
      obtain ⟨j, hj, m', rfl, hm'⟩ := ih h1
      exact ⟨j + 1, by omega, m', by ring, hm'⟩
    · obtain ⟨r, hr⟩ := h
      have hqr : q ∣ m * r := ⟨q ^ k * y, by rw [← hr]; ring⟩
      obtain ⟨r', rfl⟩ := (hq.dvd_or_dvd hqr).resolve_left hqm
      have h1 : m ∣ q ^ k * y := by
        refine ⟨r', ?_⟩
        have : q * (q ^ k * y) = q * (m * r') := by
          rw [← mul_assoc q (q ^ k), ← pow_succ', hr]; ring
        exact mul_left_cancel₀ hq.ne_zero this
      obtain ⟨j, hj, m', h2, hm'⟩ := ih h1
      exact ⟨j, by omega, m', h2, hm'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_pow_mul_of_dvd_pow_mul_of_unit_or_prime {q : D} (hq : IsUnit q ∨ Prime q) (k : ℕ) {m y : D} (h : m ∣ q ^ k * y) :
    ∃ j ≤ k, ∃ m', m = q ^ j * m' ∧ m' ∣ y := by
  rcases hq with hu | hp
  · exact ⟨0, Nat.zero_le _, m, by simp, (IsUnit.dvd_mul_left (hu.pow k)).1 h⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_pow_mul_of_dvd_pow_mul_of_prime hp k h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_unit_monomial_of_dvd_prod {ι : Type*} [DecidableEq ι] (x : ι → D) (e : ι → ℕ) :
    ∀ (s : Finset ι), (∀ l ∈ s, e l ≠ 0 → IsUnit (x l) ∨ Prime (x l)) → ∀ m : D, m ∣ ∏ l ∈ s, x l ^ e l →
      ∃ (u : Dˣ) (a : ι → ℕ), (∀ l, a l ≤ e l) ∧ m = u * ∏ l ∈ s, x l ^ a l := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ m hm
    rw [Finset.prod_empty] at hm
    exact ⟨(isUnit_of_dvd_one hm).unit, 0, fun _ => Nat.zero_le _, by simp⟩
  | @insert i s hi ih =>
    intro hx m hm
    rw [Finset.prod_insert hi] at hm
    have hs : ∀ l ∈ s, e l ≠ 0 → IsUnit (x l) ∨ Prime (x l) :=
      fun l hl => hx l (Finset.mem_insert_of_mem hl)
    obtain ⟨j, hj, m', rfl, hm'⟩ : ∃ j ≤ e i, ∃ m', m = x i ^ j * m' ∧ m' ∣ ∏ l ∈ s, x l ^ e l := by
      by_cases he : e i = 0
      · refine ⟨0, Nat.zero_le _, m, by simp, ?_⟩
        simpa [he] using hm
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_pow_mul_of_dvd_pow_mul_of_unit_or_prime (hx i (Finset.mem_insert_self i s) he) (e i) hm
    obtain ⟨u, a, ha, rfl⟩ := ih hs m' hm'
    refine ⟨u, Function.update a i j, fun l => ?_, ?_⟩
    · by_cases hl : l = i
      · subst hl; simpa using hj
      · simpa [Function.update_of_ne hl] using ha l
    · rw [Finset.prod_insert hi, Function.update_self]
      have : ∏ l ∈ s, x l ^ Function.update a i j l = ∏ l ∈ s, x l ^ a l :=
        Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (by rintro rfl; exact hi hl)]
      rw [this]; ring

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_monomial_of_mul_eq_monomial {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Subalgebra k K) (x : ι → K)
    (hxR : ∀ l, x l ∈ R) (e : ι → ℕ)
    (hx : ∀ l, e l ≠ 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x l) ∨ Prime (⟨x l, hxR l⟩ : R)) (m r : K) (hm : m ∈ R)
    (hr : r ∈ R) (h : ∏ l, x l ^ e l = r * m) :
    ∃ (w : K) (a : ι → ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ (∀ l, a l ≤ e l) ∧ m = w * ∏ l, x l ^ a l := by
  set X : ι → R := fun l => ⟨x l, hxR l⟩ with hX
  have hx' : ∀ l ∈ (Finset.univ : Finset ι), e l ≠ 0 → IsUnit (X l) ∨ Prime (X l) := by
    intro l _ hl
    rcases hx l hl with ⟨h1, h2, h3⟩ | hp
    · left
      exact isUnit_iff_exists_inv.2 ⟨⟨(x l)⁻¹, h3⟩, Subtype.ext (by simp [hX, mul_inv_cancel₀ h2])⟩
    · exact Or.inr hp
  have hdvd : (⟨m, hm⟩ : R) ∣ ∏ l ∈ Finset.univ, X l ^ e l := by
    refine ⟨⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    simp [hX, h, mul_comm]
  obtain ⟨u, a, ha, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_unit_monomial_of_dvd_prod X e Finset.univ hx' ⟨m, hm⟩ hdvd
  have hm' : m = ((u : R) : K) * ∏ l, x l ^ a l := by
    have := congrArg (fun z : R => (z : K)) hu
    simpa [hX] using this
  refine ⟨((u : R) : K), a, ⟨(u : R).2, ?_, ?_⟩, ha, hm'⟩
  · intro h0
    have : ((u : R) : R) = 0 := Subtype.ext (by simp at h0 ⊢)
    exact u.ne_zero this
  · have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Rˣ) : R)).2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.DivisibilityOfMonomials
