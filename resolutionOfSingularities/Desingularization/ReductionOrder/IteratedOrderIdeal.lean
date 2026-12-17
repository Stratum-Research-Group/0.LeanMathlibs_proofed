import Desingularization.ReductionOrder.OrderIdeal

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals

variable {P : Type*} [CommRing P] {R : Type*} [CommRing R] [Algebra P R] {τ : Type*} {j : ℕ}

theorem algHom_eq_of_isUnit_jacobian (φ ψ : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries τ R)
    (F : ℕ → Ideal (MvPowerSeries τ R))
    (hF1 : ∀ M x y, x ∈ F 1 → y ∈ F M → x * y ∈ F (M + 1)) (hF0 : ∀ x, x ∈ F 0)
    (hsep : ∀ n x, (∀ M, ∃ y ∈ F M, x - y ∈ orderIdeal n) → x ∈ orderIdeal n)
    (hφ1 : ∀ l, φ (X l) ∈ F 1)
    (hc : ∀ l, constantCoeff (φ (X l)) = constantCoeff (ψ (X l)))
    (β : Fin j → MvPowerSeries (Fin j) P) (hβ : ∀ m, φ (β m) = ψ (β m))
    (hA : IsUnit (Matrix.of fun m l => constantCoeff (ψ (MvPowerSeries.pderiv (R := P) l (β m)))).det) : φ = ψ := by
  classical
  have hΔ : ∀ n l, φ (X l) - ψ (X l) ∈ orderIdeal n := by
    intro n
    induction n with
    | zero => intro l; exact mem_orderIdeal_zero _
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; intro l; rw [zero_add, mem_orderIdeal_one_iff, map_sub, hc l, sub_self]
      · have hD := fun m => sub_sub_sum_pderiv_mem_orderIdeal_succ φ ψ F hF1 hF0 hsep hφ1 n hpos ih (β m)
        simp only [hβ, sub_self, zero_sub, neg_mem_iff] at hD
        intro l K hK
        rcases Nat.lt_or_ge K.degree n with hlt | hge
        · exact ih l K hlt
        have hKn : K.degree = n := by omega
        have hinj : Function.Injective
            (Matrix.of fun m l => constantCoeff (ψ (MvPowerSeries.pderiv (R := P) l (β m)))).mulVec :=
          Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hA)
        have hv : (Matrix.of fun m l => constantCoeff (ψ (MvPowerSeries.pderiv (R := P) l (β m)))).mulVec
            (fun l => coeff K (φ (X l) - ψ (X l))) = 0 := by
          funext m
          have := hD m K (by omega)
          rw [map_sum] at this
          simp only [coeff_mul_of_mem_orderIdeal (ih _) hKn] at this
          simpa [Matrix.mulVec, dotProduct] using this
        have h3 := congrFun (hinj (hv.trans (Matrix.mulVec_zero _).symm)) l
        exact h3
  have hX : ∀ l, φ (X l) = ψ (X l) := fun l =>
    sub_eq_zero.1 (eq_zero_of_forall_mem_orderIdeal fun n => hΔ n l)
  refine algHom_ext_of_separatedFiltration φ ψ F hF1 hF0 ?_ hX hφ1
  intro x hx
  exact eq_zero_of_forall_mem_orderIdeal fun n => hsep n x fun M => ⟨x, hx M, by rw [sub_self]; exact Ideal.zero_mem _⟩

def iteratedOrderIdeal (M : ℕ) : Ideal (MvPowerSeries τ (MvPowerSeries (Fin j) P)) where
  carrier := {F | ∀ K J, K.degree + J.degree < M → coeff J (coeff K F) = 0}
  add_mem' := by
    intro a b ha hb K J h
    simp only [Set.mem_setOf_eq] at ha hb
    rw [map_add, map_add, ha K J h, hb K J h, add_zero]
  zero_mem' := by intro K J _; simp
  smul_mem' := by
    intro c F hF K J h
    classical
    simp only [Set.mem_setOf_eq] at hF
    rw [smul_eq_mul, coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
    have h2 : y.1.degree + y.2.degree = J.degree := by rw [← hy, map_add]
    rw [hF x.2 y.2 (by omega), mul_zero]

lemma mul_mem_iteratedOrderIdeal_add {M N : ℕ} {x y : MvPowerSeries τ (MvPowerSeries (Fin j) P)} (hx : x ∈ iteratedOrderIdeal M) (hy : y ∈ iteratedOrderIdeal N) :
    x * y ∈ iteratedOrderIdeal (M + N) := by
  classical
  intro K J h
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
  have h1 : a.1.degree + a.2.degree = K.degree := by rw [← ha, map_add]
  have h2 : b.1.degree + b.2.degree = J.degree := by rw [← hb, map_add]
  rcases lt_or_ge (a.1.degree + b.1.degree) M with hl | hl
  · rw [hx a.1 b.1 hl, zero_mul]
  · rw [hy a.2 b.2 (by omega), mul_zero]

lemma mem_iteratedOrderIdeal_zero (x : MvPowerSeries τ (MvPowerSeries (Fin j) P)) : x ∈ iteratedOrderIdeal 0 := fun K J h => by omega

lemma mem_orderIdeal_of_approx_iteratedOrderIdeal (n : ℕ) (x : MvPowerSeries τ (MvPowerSeries (Fin j) P))
    (h : ∀ M, ∃ y ∈ iteratedOrderIdeal M, x - y ∈ orderIdeal n) : x ∈ orderIdeal n := by
  intro K hK
  ext J
  obtain ⟨y, hy, hxy⟩ := h (K.degree + J.degree + 1)
  have h1 := hxy K hK
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, hy K J (by omega)]; rfl

lemma mem_orderIdeal_of_approx_orderIdeal (n : ℕ) (x : MvPowerSeries τ R) (h : ∀ M, ∃ y ∈ orderIdeal M, x - y ∈ orderIdeal n) :
    x ∈ orderIdeal n := by
  obtain ⟨y, hy, hxy⟩ := h n
  have : x = (x - y) + y := by ring
  rw [this]; exact Ideal.add_mem _ hxy hy

end Desingularization.NilpotentDerivations.OrderIdeals
