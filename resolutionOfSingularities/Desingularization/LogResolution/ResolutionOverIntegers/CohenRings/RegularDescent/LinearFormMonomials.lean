import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Data.Finsupp.MonomialOrder

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation

open MvPolynomial

variable {k : Type*} [CommRing k] {n m p : ℕ}

noncomputable def linearForm (e : Fin m → Fin n) (a b : Fin m → k) (i : Fin m) : MvPolynomial (Fin n) k :=
  C (a i) + C (b i) * X (e i)

noncomputable def linearFormMonomial (e : Fin m → Fin n) (a b : Fin m → k) (α : Fin m → Fin p) : MvPolynomial (Fin n) k :=
  ∏ i, linearForm e a b i ^ (α i : ℕ)

noncomputable def exponentEmbedding (e : Fin m → Fin n) (α : Fin m → Fin p) : Fin n →₀ ℕ :=
  ∑ i, (α i : ℕ) • Finsupp.single (e i) 1

theorem exponentEmbedding_apply_eq_sum (e : Fin m → Fin n) (α : Fin m → Fin p) (j : Fin n) :
    exponentEmbedding e α j = ∑ i, (α i : ℕ) * (if e i = j then 1 else 0) := by
  classical
  simp [exponentEmbedding, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem exponentEmbedding_apply {e : Fin m → Fin n} (he : Function.Injective e) (α : Fin m → Fin p) (i : Fin m) :
    exponentEmbedding e α (e i) = α i := by
  rw [exponentEmbedding_apply_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [he.ne hj]
  · simp

theorem exponentEmbedding_lt [NeZero p] {e : Fin m → Fin n} (he : Function.Injective e) (α : Fin m → Fin p) (j : Fin n) :
    exponentEmbedding e α j < p := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj; rw [exponentEmbedding_apply he]; exact (α i).isLt
  · push Not at hj
    rw [exponentEmbedding_apply_eq_sum]; simp [hj]; exact Nat.pos_of_ne_zero (NeZero.ne p)

theorem exponentEmbedding_inj {e : Fin m → Fin n} (he : Function.Injective e) {α β : Fin m → Fin p}
    (h : exponentEmbedding e α = exponentEmbedding e β) : α = β := by
  funext i; apply Fin.ext
  have := congrArg (fun f => f (e i)) h
  simpa [exponentEmbedding_apply he] using this

section

variable [IsDomain k]

theorem degreeOf_linearForm_le (e : Fin m → Fin n) (a b : Fin m → k) (i : Fin m) (j : Fin n) :
    degreeOf j (linearForm e a b i) ≤ if e i = j then 1 else 0 := by
  classical
  unfold linearForm
  refine (degreeOf_add_le _ _ _).trans ?_
  rw [degreeOf_C, zero_max]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  by_cases h : e i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem le_exponentEmbedding_of_mem_support_linearFormMonomial (e : Fin m → Fin n) (a b : Fin m → k) (α : Fin m → Fin p) {w : Fin n →₀ ℕ}
    (hw : w ∈ (linearFormMonomial e a b α).support) (j : Fin n) : w j ≤ exponentEmbedding e α j := by
  refine (monomial_le_degreeOf j hw).trans ?_
  unfold linearFormMonomial
  refine (degreeOf_prod_le _ _ _).trans ?_
  rw [exponentEmbedding_apply_eq_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (degreeOf_linearForm_le e a b i j))

end

section

variable [IsDomain k]

noncomputable abbrev lexOrder : MonomialOrder (Fin n) := MonomialOrder.lex

theorem linearForm_ne_zero {e : Fin m → Fin n} {a b : Fin m → k} (hb : ∀ i, b i ≠ 0) (i : Fin m) : linearForm e a b i ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single (e i) 1)) h
  classical
  simp [linearForm, coeff_C, coeff_C_mul, coeff_X] at this
  rw [if_neg (fun h => by simpa using h.symm), zero_add] at this
  exact hb i this

theorem degree_linearForm {e : Fin m → Fin n} {a b : Fin m → k} (hb : ∀ i, b i ≠ 0) (i : Fin m) :
    (lexOrder (n := n)).degree (linearForm e a b i) = Finsupp.single (e i) 1 := by
  classical
  have h1 : (lexOrder (n := n)).degree (C (b i) * X (e i) : MvPolynomial (Fin n) k) = Finsupp.single (e i) 1 := by
    rw [C_mul_X_eq_monomial, MonomialOrder.degree_monomial, if_neg (hb i)]
  unfold linearForm
  rw [add_comm, MonomialOrder.degree_add_of_lt] <;> rw [h1]
  rw [MonomialOrder.degree_C]
  refine lt_of_le_of_ne (by rw [map_zero]; exact MonomialOrder.zero_le lexOrder _) ?_
  intro h
  have := (lexOrder (n := n)).toSyn.injective h
  exact (Finsupp.single_ne_zero.2 one_ne_zero) this.symm

theorem linearFormMonomial_ne_zero {e : Fin m → Fin n} {a b : Fin m → k} (hb : ∀ i, b i ≠ 0) (α : Fin m → Fin p) : linearFormMonomial e a b α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (linearForm_ne_zero hb i))

theorem degree_linearFormMonomial {e : Fin m → Fin n} {a b : Fin m → k} (hb : ∀ i, b i ≠ 0) (α : Fin m → Fin p) :
    (lexOrder (n := n)).degree (linearFormMonomial e a b α) = exponentEmbedding e α := by
  unfold linearFormMonomial exponentEmbedding
  rw [MonomialOrder.degree_prod (fun i _ => pow_ne_zero _ (linearForm_ne_zero hb i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MonomialOrder.degree_pow, degree_linearForm hb]

theorem eq_zero_of_coeff_sum_linearFormMonomial_eq_zero {e : Fin m → Fin n} (he : Function.Injective e) {a b : Fin m → k} (hb : ∀ i, b i ≠ 0)
    (d : (Fin m → Fin p) → k) (h : ∀ β : Fin m → Fin p, coeff (exponentEmbedding e β) (∑ α, C (d α) * linearFormMonomial e a b α) = 0) :
    d = 0 := by
  classical
  by_contra hd
  have hne : (Finset.univ.filter (fun α => d α ≠ 0)).Nonempty := by
    obtain ⟨α, hα⟩ := Function.ne_iff.1 hd
    exact ⟨α, by simpa using hα⟩
  obtain ⟨α0, hα0, hmax⟩ := Finset.exists_max_image _ (fun α => (lexOrder (n := n)).toSyn (exponentEmbedding e α)) hne
  have hα0' : d α0 ≠ 0 := by simpa using hα0
  have hh := h α0
  rw [coeff_sum, Finset.sum_eq_single α0] at hh
  · rw [coeff_C_mul, ← degree_linearFormMonomial hb α0] at hh
    exact mul_ne_zero hα0' ((lexOrder (n := n)).leadingCoeff_ne_zero_iff.2 (linearFormMonomial_ne_zero hb α0)) hh
  · intro α _ hα
    rw [coeff_C_mul]
    by_cases hdα : d α = 0
    · rw [hdα, zero_mul]
    · rw [MonomialOrder.coeff_eq_zero_of_lt, mul_zero]
      rw [degree_linearFormMonomial hb]
      refine lt_of_le_of_ne (hmax α (by simpa using hdα)) ?_
      intro h'
      exact hα (exponentEmbedding_inj he ((lexOrder (n := n)).toSyn.injective h'))
  · simp

end

section

variable [IsDomain k] [CharP k p] [Fact p.Prime]

theorem eq_and_eq_mul_of_dvd_of_add_eq {p u w b g : ℕ} (hu : p ∣ u) (hw : w < p) (hb : b < p) (h : u + w = b + p * g) :
    w = b ∧ u = p * g := by
  obtain ⟨c, rfl⟩ := hu
  have h1 := congrArg (· % p) h
  simp only [add_comm (p * c) w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hb] at h1
  subst h1
  exact ⟨rfl, Nat.add_right_cancel (h.trans (add_comm _ _))⟩

set_option maxHeartbeats 1600000 in
theorem coeff_pow_mul_linearFormMonomial {e : Fin m → Fin n} (he : Function.Injective e) (a b : Fin m → k)
    (G : MvPowerSeries (Fin n) k) (α β : Fin m → Fin p) (γ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (exponentEmbedding e β + p • γ) (G ^ p * (linearFormMonomial e a b α : MvPowerSeries (Fin n) k)) =
      MvPowerSeries.coeff γ G ^ p * coeff (exponentEmbedding e β) (linearFormMonomial e a b α) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have : ExpChar k p := ExpChar.prime Fact.out
  rw [← MvPowerSeries.map_frobenius_expand p hp0, MvPowerSeries.coeff_mul,
    Finset.sum_eq_single (p • γ, exponentEmbedding e β)]
  · rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_smul, frobenius_def, MvPolynomial.coeff_coe]
  · rintro ⟨u, w⟩ huw hne
    rw [Finset.mem_antidiagonal] at huw
    by_cases hw : coeff w (linearFormMonomial e a b α) = 0
    · simp [MvPolynomial.coeff_coe, hw]
    by_cases hdiv : ∀ j, p ∣ u j
    · exfalso; apply hne
      have hlt : ∀ j, w j < p := fun j =>
        lt_of_le_of_lt (le_exponentEmbedding_of_mem_support_linearFormMonomial e a b α (mem_support_iff.2 hw) j) (exponentEmbedding_lt he α j)
      have key : ∀ j, w j = exponentEmbedding e β j ∧ u j = p * γ j := fun j =>
        eq_and_eq_mul_of_dvd_of_add_eq (hdiv j) (hlt j) (exponentEmbedding_lt he β j) (by
          have := congrArg (fun f => f j) huw; simpa using this)
      refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_)
      · simp [(key j).2]
      · simp [(key j).1]
    · push Not at hdiv
      obtain ⟨j, hj⟩ := hdiv
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_of_not_dvd p hp0 _ hj, map_zero, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_antidiagonal]
    exact add_comm (p • γ) (exponentEmbedding e β)

theorem eq_zero_of_sum_pow_mul_linearFormMonomial_eq_zero {e : Fin m → Fin n} (he : Function.Injective e) {a b : Fin m → k} (hb : ∀ i, b i ≠ 0)
    (G : (Fin m → Fin p) → MvPowerSeries (Fin n) k)
    (h : ∑ α, G α ^ p * (linearFormMonomial e a b α : MvPowerSeries (Fin n) k) = 0) (α : Fin m → Fin p) : G α = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  ext γ
  rw [map_zero]
  have hd := eq_zero_of_coeff_sum_linearFormMonomial_eq_zero he hb (fun α => MvPowerSeries.coeff γ (G α) ^ p) (fun β => by
    have := congrArg (MvPowerSeries.coeff (exponentEmbedding e β + p • γ)) h
    rw [map_sum, map_zero] at this
    simp only [coeff_pow_mul_linearFormMonomial he] at this
    rw [coeff_sum]; simpa only [coeff_C_mul] using this)
  have := congrFun hd α
  simp only [Pi.zero_apply] at this
  exact (pow_eq_zero_iff hp0).1 this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LinearFormMonomialValuation
