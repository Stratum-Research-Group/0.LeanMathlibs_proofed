import Mathlib
open Algebra
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

variable {O Rs M : Type*} [CommRing O] [CommRing Rs] [Algebra O Rs] [AddCommGroup M] [Module O M] [Module Rs M]

theorem derivation_aeval (Δ : Derivation O Rs M) (P : Polynomial Rs) (hP : ∀ i, Δ (P.coeff i) = 0) (θ : Rs) :
    Δ (P.eval θ) = P.derivative.eval θ • Δ θ := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum, Polynomial.sum, map_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, hP i, smul_zero, add_zero, Derivation.leibniz_pow, mul_smul, mul_smul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul Rs]

theorem derivation_ext_adjoin (Δ : Derivation O Rs M) {g : Set Rs} (hg : ∀ x ∈ g, Δ x = 0) :
    ∀ x ∈ Algebra.adjoin O g, Δ x = 0 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap a => exact Δ.map_algebraMap a
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | mul x y _ _ ihx ihy => rw [Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]

theorem derivation_apply_eq_zero (Δ : Derivation O Rs M) (g : Set Rs) (θ : Rs) (P : Polynomial Rs)
    (hPc : ∀ i, P.coeff i ∈ Algebra.adjoin O g)
    (hPθ : P.eval θ = 0) (hu : IsUnit (P.derivative.eval θ))
    (hfrac : ∀ f : Rs, ∃ a ∈ Algebra.adjoin O (insert θ g), ∃ b ∈ Algebra.adjoin O (insert θ g),
      IsUnit b ∧ f * b = a)
    (hg : ∀ x ∈ g, Δ x = 0) (f : Rs) : Δ f = 0 := by
  have h1 := derivation_ext_adjoin Δ hg
  have h2 : Δ θ = 0 := by
    have h := derivation_aeval Δ P (fun i => h1 _ (hPc i)) θ
    rw [hPθ, map_zero] at h
    exact (hu.smul_eq_zero).1 h.symm
  have h3 := derivation_ext_adjoin Δ (g := insert θ g) (by
    rintro x (rfl | hx)
    · exact h2
    · exact hg x hx)
  obtain ⟨a, ha, b, hb, hbu, hfb⟩ := hfrac f
  have h4 := Δ.leibniz f b
  rw [hfb, h3 a ha, h3 b hb, smul_zero, zero_add] at h4
  exact (hbu.smul_eq_zero).1 h4.symm

theorem leibniz_prod {ι : Type*} [DecidableEq ι] (Δ : Derivation O Rs M) (s : Finset ι) (f : ι → Rs) :
    Δ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • Δ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
      mul_smul]

theorem derivation_eq_zero {J : Type*} [Fintype J] [DecidableEq J] (D' : Derivation O Rs M)
    (δ : J → Derivation O Rs Rs) (E : J → M) (π' : Rs)
    (star : ∀ f, π' • D' f = ∑ j, δ j f • E j) (t ν : J → Rs) (A : Matrix J J Rs)
    (hA : ∀ i j, δ j (t i) = ν i * A i j)
    (ht : ∀ i, D' (t i) = 0) (P : Rs) (hP : ∀ i, ν i ∣ P) (f : Rs) : (P * A.det * π') • D' f = 0 := by
  have h1 : ∀ i, P • ∑ j, A i j • E j = 0 := by
    intro i
    obtain ⟨q, rfl⟩ := hP i
    have h := star (t i)
    rw [ht i, smul_zero] at h
    simp only [hA, mul_smul] at h
    rw [← Finset.smul_sum] at h
    rw [mul_comm, mul_smul, ← h, smul_zero]
  have h2 : ∀ l, (P * A.det) • E l = 0 := by
    intro l
    have h : A.det • E l = ∑ i, A.adjugate l i • ∑ j, A i j • E j := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have hm : ∀ j, ∑ i, A.adjugate l i * A i j = (A.det • (1 : Matrix J J Rs)) l j := fun j => by
        rw [← Matrix.adjugate_mul, Matrix.mul_apply]
      simp only [hm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul]
      simp
    rw [mul_smul, h, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_comm, h1 i, smul_zero]
  rw [mul_smul, star f, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_comm, h2 j, smul_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
