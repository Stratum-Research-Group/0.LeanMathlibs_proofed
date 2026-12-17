import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoeffsBoundedOfEvalBound

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Polynomial

variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

def PolyCoeffsBounded (v : AbsoluteValue Kf ℝ) (M : ℝ) (K : Kf[X]) : Prop := ∀ k, v (K.coeff k) ≤ M

theorem polyCoeffsBounded_mul (hna : IsNonarchimedean v) {K L : Kf[X]} (hK : PolyCoeffsBounded v 1 K) (hL : PolyCoeffsBounded v 1 L) : PolyCoeffsBounded v 1 (K * L) :=
  fun k => by
  rw [Polynomial.coeff_mul]
  apply apply_sum_le_of_forall_le hna _ _ zero_le_one
  intro x _
  rw [map_mul]
  calc v (K.coeff x.1) * v (L.coeff x.2) ≤ 1 * 1 := by
        gcongr
        · exact hK _
        · exact hL _
    _ = 1 := one_mul 1

theorem polyCoeffsBounded_prod (hna : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → Kf[X])
    (h : ∀ i ∈ s, PolyCoeffsBounded v 1 (f i)) : PolyCoeffsBounded v 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact polyCoeffsBounded_mul hna (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polyCoeffsBounded_basisDivisor (x y : Kf) (hxy : v (x - y) = 1) (hy : v y ≤ 1) (hna : IsNonarchimedean v) :
    PolyCoeffsBounded v 1 (Lagrange.basisDivisor x y) := by
  unfold Lagrange.basisDivisor
  apply polyCoeffsBounded_mul hna
  · intro k; rw [Polynomial.coeff_C]; split_ifs
    · rw [map_inv₀, hxy, inv_one]
    · simp
  · intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> simp_all

theorem exists_mem_eval_eq_one_of_natDegree_lt_card (hna : IsNonarchimedean v) (K : Kf[X]) (hK1 : PolyCoeffsBounded v 1 K) (hK : ∃ k, v (K.coeff k) = 1)
    (s : Finset Kf) (hs1 : ∀ y ∈ s, v y ≤ 1) (hsd : ∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → v (y - y') = 1)
    (hcard : K.natDegree < s.card) : ∃ y ∈ s, v (K.eval y) = 1 := by
  classical
  by_contra hno
  push Not at hno
  have hlt : ∀ y ∈ s, v (K.eval y) < 1 := by
    intro y hy
    refine lt_of_le_of_ne ?_ (hno y hy)
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply apply_sum_le_of_forall_le hna _ _ zero_le_one
    intro k _
    rw [map_mul, map_pow]
    calc v (K.coeff k) * v y ^ k ≤ 1 * 1 := by
          gcongr
          · exact hK1 k
          · exact pow_le_one₀ (v.nonneg _) (hs1 y hy)
      _ = 1 := one_mul 1
  have hdeg : K.degree < s.card := by
    calc K.degree ≤ K.natDegree := Polynomial.degree_le_natDegree
      _ < s.card := by exact_mod_cast hcard
  have hinj : Set.InjOn (id : Kf → Kf) s := fun _ _ _ _ h => h
  have he := Lagrange.eq_interpolate (v := id) (s := s) (f := K) hinj hdeg
  obtain ⟨k, hk⟩ := hK
  have hcoef : v (K.coeff k) < 1 := by
    rw [he, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    apply finset_sum_lt_of_forall_lt hna zero_lt_one
    intro i hi
    rw [Polynomial.coeff_C_mul, map_mul]
    have hb : v ((Lagrange.basis s id i).coeff k) ≤ 1 := by
      unfold Lagrange.basis
      apply polyCoeffsBounded_prod hna
      intro j hj
      exact polyCoeffsBounded_basisDivisor _ _ (hsd i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
        (hs1 j (Finset.mem_of_mem_erase hj)) hna
    calc v (K.eval (id i)) * v ((Lagrange.basis s id i).coeff k) ≤ v (K.eval (id i)) * 1 := by
          gcongr
      _ < 1 := by rw [mul_one]; exact hlt i hi
  rw [hk] at hcoef
  exact lt_irrefl _ hcoef

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
