import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Foliation.AllRanks.Local.GoodLocus.InitialFormsIndependent
import Foliation.AllRanks.Local.GoodLocus.IzumiExtension

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPolynomial

section Approx

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] {n : ℕ}
  {x : Fin n → R} (hspan : Ideal.span (Set.range x) = maximalIdeal R)
  (hres : ∀ z : R, ∃ c : k, z - algebraMap k R c ∈ maximalIdeal R)

include hspan hres in
theorem exists_polynomial_approx_mod_sq : ∀ r ∈ maximalIdeal R, ∃ Q : MvPolynomial (Fin n) k,
    aeval x Q ∈ maximalIdeal R ∧ r - aeval x Q ∈ maximalIdeal R ^ 2 := by
  intro r hr
  rw [← hspan] at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, by rw [aeval_X]; exact hspan ▸ Ideal.subset_span ⟨i, rfl⟩, by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨Qa, ha1, ha2⟩ := ha
    obtain ⟨Qb, hb1, hb2⟩ := hb
    refine ⟨Qa + Qb, by rw [map_add]; exact add_mem ha1 hb1, ?_⟩
    have := add_mem ha2 hb2
    rw [map_add]; convert this using 1; ring
  | smul a r hr' ih =>
    obtain ⟨Q, h1, h2⟩ := ih
    obtain ⟨c, hc⟩ := hres a
    have hrm : r ∈ maximalIdeal R := hspan ▸ hr'
    refine ⟨C c * Q, ?_, ?_⟩
    · rw [map_mul, aeval_C]; exact Ideal.mul_mem_left _ _ h1
    · rw [map_mul, aeval_C, smul_eq_mul]
      have e : a * r - algebraMap k R c * aeval x Q =
          (a - algebraMap k R c) * r + algebraMap k R c * (r - aeval x Q) := by ring
      rw [e]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ h2)
      rw [pow_two]; exact Ideal.mul_mem_mul hc hrm

include hspan hres in
theorem exists_polynomial_approx_step : ∀ (N : ℕ), ∀ r ∈ maximalIdeal R ^ N, ∃ Q : MvPolynomial (Fin n) k,
    aeval x Q ∈ maximalIdeal R ^ N ∧ r - aeval x Q ∈ maximalIdeal R ^ (N + 1) := by
  intro N
  induction N with
  | zero =>
    intro r _
    obtain ⟨c, hc⟩ := hres r
    exact ⟨C c, by simp, by rw [aeval_C, zero_add, pow_one]; exact hc⟩
  | succ N ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨Qa, ha1, ha2⟩ := ih a ha
      obtain ⟨Qb, hb1, hb2⟩ := exists_polynomial_approx_mod_sq hspan hres b hb
      refine ⟨Qa * Qb, ?_, ?_⟩
      · rw [map_mul, pow_succ]; exact Ideal.mul_mem_mul ha1 hb1
      · rw [map_mul]
        have e : a * b - aeval x Qa * aeval x Qb =
            (a - aeval x Qa) * b + aeval x Qa * (b - aeval x Qb) := by ring
        rw [e]
        refine add_mem ?_ ?_
        · have := Ideal.mul_mem_mul ha2 hb
          rwa [← pow_succ] at this
        · have := Ideal.mul_mem_mul ha1 hb2
          rwa [← pow_add] at this
    · rintro a b ⟨Qa, ha1, ha2⟩ ⟨Qb, hb1, hb2⟩
      refine ⟨Qa + Qb, by rw [map_add]; exact add_mem ha1 hb1, ?_⟩
      have := add_mem ha2 hb2
      rw [map_add]; convert this using 1; ring

include hspan hres in
theorem exists_polynomial_approx_mod_pow (N : ℕ) (z : R) : ∃ P : MvPolynomial (Fin n) k, z - aeval x P ∈ maximalIdeal R ^ N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, -, hQ⟩ := exists_polynomial_approx_step hspan hres N _ hP
    exact ⟨P + Q, by rw [map_add, ← sub_sub]; exact hQ⟩

noncomputable def cohenTaylorSeries (z : R) : MvPowerSeries (Fin n) k :=
  fun α => coeff α (Classical.choose (exists_polynomial_approx_mod_pow hspan hres (α.degree + 1) z))

end Approx

section Chart

variable {k R : Type*} [Field k] [Infinite k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
  {n : ℕ} {x : Fin n → R} (hspan : Ideal.span (Set.range x) = maximalIdeal R)
  (hres : ∀ z : R, ∃ c : k, z - algebraMap k R c ∈ maximalIdeal R)
  (hdim : (n : WithBot ℕ∞) ≤ ringKrullDim R)

open CodimOne.Local

include hdim in
theorem cohenTaylorSeries_sub_mem (z : R) (P : MvPolynomial (Fin n) k) (N : ℕ)
    (hP : z - aeval x P ∈ maximalIdeal R ^ N) :
    cohenTaylorSeries hspan hres z - (P : MvPowerSeries (Fin n) k) ∈ varsIdeal (Fin n) k ^ N := by
  rw [mem_varsIdeal_pow_iff]
  intro α hα
  rw [map_sub, MvPolynomial.coeff_coe, sub_eq_zero]
  have hQ := Classical.choose_spec (exists_polynomial_approx_mod_pow hspan hres (α.degree + 1) z)
  show coeff α (Classical.choose (exists_polynomial_approx_mod_pow hspan hres (α.degree + 1) z)) = coeff α P
  have hdiff : aeval x (P - Classical.choose (exists_polynomial_approx_mod_pow hspan hres (α.degree + 1) z)) ∈
      maximalIdeal R ^ (α.degree + 1) := by
    have := sub_mem hQ (Ideal.pow_le_pow_right (show α.degree + 1 ≤ N by omega) hP)
    rw [map_sub]; convert this using 1; ring
  have := low_coeff_eq_zero_of_aeval_mem_pow hspan hdim _ _ hdiff α (Nat.lt_succ_self _)
  rw [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at this
  exact this.symm

include hdim in
theorem cohenTaylorSeries_eq_of_approx (f : MvPowerSeries (Fin n) k) (z : R)
    (h : ∀ N, ∃ P : MvPolynomial (Fin n) k, z - aeval x P ∈ maximalIdeal R ^ N ∧
      f - (P : MvPowerSeries (Fin n) k) ∈ varsIdeal (Fin n) k ^ N) : cohenTaylorSeries hspan hres z = f := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨P, h1, h2⟩ := h N
  have := sub_mem (cohenTaylorSeries_sub_mem hspan hres hdim z P N h1) h2
  convert this using 1; ring

include hdim in
theorem cohenTaylorSeries_mul (z w : R) : cohenTaylorSeries hspan hres (z * w) = cohenTaylorSeries hspan hres z * cohenTaylorSeries hspan hres w := by
  apply cohenTaylorSeries_eq_of_approx hspan hres hdim
  intro N
  obtain ⟨P, hP⟩ := exists_polynomial_approx_mod_pow hspan hres N z
  obtain ⟨Q, hQ⟩ := exists_polynomial_approx_mod_pow hspan hres N w
  refine ⟨P * Q, ?_, ?_⟩
  · rw [map_mul]
    have e : z * w - aeval x P * aeval x Q = (z - aeval x P) * w + aeval x P * (w - aeval x Q) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_left _ _ hQ)
  · rw [MvPolynomial.coe_mul]
    have e : cohenTaylorSeries hspan hres z * cohenTaylorSeries hspan hres w - (P : MvPowerSeries (Fin n) k) * Q =
        (cohenTaylorSeries hspan hres z - P) * cohenTaylorSeries hspan hres w + (P : MvPowerSeries (Fin n) k) * (cohenTaylorSeries hspan hres w - Q) := by
      ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ (cohenTaylorSeries_sub_mem hspan hres hdim z P N hP))
      (Ideal.mul_mem_left _ _ (cohenTaylorSeries_sub_mem hspan hres hdim w Q N hQ))

include hdim in
theorem cohenTaylorSeries_add (z w : R) : cohenTaylorSeries hspan hres (z + w) = cohenTaylorSeries hspan hres z + cohenTaylorSeries hspan hres w := by
  apply cohenTaylorSeries_eq_of_approx hspan hres hdim
  intro N
  obtain ⟨P, hP⟩ := exists_polynomial_approx_mod_pow hspan hres N z
  obtain ⟨Q, hQ⟩ := exists_polynomial_approx_mod_pow hspan hres N w
  refine ⟨P + Q, ?_, ?_⟩
  · have := add_mem hP hQ
    rw [map_add]; convert this using 1; ring
  · have := add_mem (cohenTaylorSeries_sub_mem hspan hres hdim z P N hP) (cohenTaylorSeries_sub_mem hspan hres hdim w Q N hQ)
    rw [MvPolynomial.coe_add]; convert this using 1; ring

include hdim in
theorem cohenTaylorSeries_algebraMap (c : k) : cohenTaylorSeries hspan hres (algebraMap k R c) = MvPowerSeries.C c := by
  apply cohenTaylorSeries_eq_of_approx hspan hres hdim
  intro N
  exact ⟨C c, by simp, by simp [MvPolynomial.coe_C]⟩

include hdim in
theorem cohenTaylorSeries_coord (i : Fin n) : cohenTaylorSeries hspan hres (x i) = MvPowerSeries.X i := by
  apply cohenTaylorSeries_eq_of_approx hspan hres hdim
  intro N
  exact ⟨X i, by simp, by simp [MvPolynomial.coe_X]⟩

noncomputable def cohenChart : R →ₐ[k] MvPowerSeries (Fin n) k where
  toFun := cohenTaylorSeries hspan hres
  map_one' := by
    have := cohenTaylorSeries_algebraMap hspan hres hdim 1
    rwa [map_one, map_one] at this
  map_mul' := cohenTaylorSeries_mul hspan hres hdim
  map_zero' := by
    have := cohenTaylorSeries_algebraMap hspan hres hdim 0
    rwa [map_zero, map_zero] at this
  map_add' := cohenTaylorSeries_add hspan hres hdim
  commutes' := fun c => by
    rw [cohenTaylorSeries_algebraMap hspan hres hdim, MvPowerSeries.c_eq_algebraMap]

theorem cohenChart_apply (z : R) : cohenChart hspan hres hdim z = cohenTaylorSeries hspan hres z := rfl

theorem cohenChart_coord (i : Fin n) : cohenChart hspan hres hdim (x i) = MvPowerSeries.X i := cohenTaylorSeries_coord hspan hres hdim i

theorem mem_pow_of_cohenChart_mem_pow (N : ℕ) (z : R) (h : cohenChart hspan hres hdim z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N) :
    z ∈ maximalIdeal R ^ N := by
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  rw [← varsIdeal_eq_maximalIdeal, cohenChart_apply] at h
  obtain ⟨P, hP⟩ := exists_polynomial_approx_mod_pow hspan hres N z
  have h1 := cohenTaylorSeries_sub_mem hspan hres hdim z P N hP
  have h2 : (P : MvPowerSeries (Fin n) k) ∈ varsIdeal (Fin n) k ^ N := by
    have := sub_mem h h1; simpa using this
  rw [mem_varsIdeal_pow_iff] at h2
  have h3 : aeval x P ∈ maximalIdeal R ^ N :=
    aeval_mem_pow_of_low_coeff_eq_zero hxm N P (fun α hα => by rw [← MvPolynomial.coeff_coe]; exact h2 α hα)
  have := add_mem hP h3
  simpa using this

theorem cohenChart_injective : Function.Injective (cohenChart hspan hres hdim) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hall : ∀ N, z ∈ maximalIdeal R ^ N := fun N =>
    mem_pow_of_cohenChart_mem_pow hspan hres hdim N z (by rw [hz]; exact Ideal.zero_mem _)
  have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (Ideal.IsMaximal.ne_top inferInstance)
  have : z ∈ ⨅ i, maximalIdeal R ^ i := Ideal.mem_iInf.2 hall
  rw [h] at this
  exact (Submodule.mem_bot R).1 this

end Chart

end Foliation.AllRanks.Local.GoodLocus
