import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.Henselization.AbhyankarIndependence

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem prod_pow_injective_of_multiplicativelyIndependentValues {m : ℕ} {x : Fin m → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) {d d' : Fin m →₀ ℕ}
    (h : ∏ i, v (x i) ^ d i = ∏ i, v (x i) ^ d' i) : d = d' := by
  have hne : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have hP : (∏ i, v (x i) ^ d' i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)
  have h1 : ∏ i, v (x i) ^ ((d i : ℤ) - d' i) = 1 := by
    simp_rw [zpow_sub₀ (hne _), zpow_natCast]
    rw [Finset.prod_div_distrib, h, div_self hP]
  have := hx.2 _ h1
  ext i
  have := congrFun this i
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

theorem prod_pow_le_valuation_eval_of_mem_support {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W)
    (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) k)) :
    ∀ d ∈ P.support, ∏ i, v (x i) ^ d i ≤ v (eval₂ (aeval W).toRingHom x P) := by
  classical
  intro d₁ hd₁
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hT : ∀ d ∈ P.support, v (T d) = ∏ i, v (x i) ^ d i := fun d hd => by
    simp only [T, map_mul, map_prod, map_pow, hW _ (MvPolynomial.mem_support_iff.1 hd), one_mul]
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) ⟨d₁, hd₁⟩
  have hsum : v (∑ d ∈ P.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 ?_
    rw [hT _ hd'.1, hT _ hd] at e
    exact prod_pow_injective_of_multiplicativelyIndependentValues hx e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  rw [heq, hsum, ← hT _ hd₁]
  exact hmax d₁ hd₁

theorem aeval_sum_elim_eq_eval_sumAlgEquiv {r s : ℕ} (x : Fin r → L) (W : Fin s → L) (Q : MvPolynomial (Fin r ⊕ Fin s) k) :
    aeval (Sum.elim x W) Q =
      eval₂ (aeval W).toRingHom x (sumAlgEquiv k (Fin r) (Fin s) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [sumAlgEquiv_C_inl]; simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p n hp =>
    rcases n with i | j
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inl]; simp
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inr]; simp

theorem algebraicIndependent_sum_elim {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : Desingularization.MultiplicativelyIndependentValues v x) (hW : Desingularization.AlgebraicIndependentResidues k v W) :
    AlgebraicIndependent k (Sum.elim x W) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hne
  set P := sumAlgEquiv k (Fin r) (Fin s) Q with hPdef
  have hP : P ≠ 0 := by
    intro h; apply hne
    exact (sumAlgEquiv k (Fin r) (Fin s)).injective (by rw [← hPdef, h, map_zero])
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 hP
  have := prod_pow_le_valuation_eval_of_mem_support hx hW P d hd
  rw [← aeval_sum_elim_eq_eval_sumAlgEquiv, hQ, map_zero, nonpos_iff_eq_zero] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (by simpa using hx.1 i)) this

theorem multiplicativelyIndependentValues_of_fin_zero (x : Fin 0 → L) : Desingularization.MultiplicativelyIndependentValues v x :=
  ⟨fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩

theorem algebraicIndependentResidues_of_fin_zero (hv : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) (W : Fin 0 → L) :
    Desingularization.AlgebraicIndependentResidues k v W := by
  intro P hP
  rw [MvPolynomial.eq_C_of_isEmpty P] at hP ⊢
  rw [aeval_C]
  exact hv _ (fun h => hP (by rw [h, map_zero]))

end Desingularization.LogResolution.Henselization.AbhyankarIndependence
