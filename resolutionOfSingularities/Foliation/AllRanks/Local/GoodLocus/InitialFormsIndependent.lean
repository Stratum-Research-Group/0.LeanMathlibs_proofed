import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPolynomial

section Line

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

theorem aeval_homogeneous_on_line {F : MvPolynomial (Fin n) k} {d : ℕ} (hF : F.IsHomogeneous d) (c : Fin n → k) (y : A) :
    aeval (fun j => algebraMap k A (c j) * y) F = algebraMap k A (eval c F) * y ^ d := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : α.degree = d := by
    have := hF (mem_support_iff.1 hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [aeval_monomial, eval_monomial, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
  simp_rw [mul_pow, Finset.prod_mul_distrib, map_pow]
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
  ring

end Line

section Mono

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

theorem aeval_mem_pow_of_low_coeff_eq_zero {I : Ideal R} {x : Fin n → R} (hx : ∀ i, x i ∈ I) (N : ℕ)
    (P : MvPolynomial (Fin n) k) (hP : ∀ α : Fin n →₀ ℕ, α.degree < N → coeff α P = 0) :
    aeval x P ∈ I ^ N := by
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun α hα => ?_
  have hN : N ≤ α.degree := by
    by_contra h; exact mem_support_iff.1 hα (hP α (not_le.1 h))
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hN ?_)
  rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

end Mono

section Gr

variable {k R : Type*} [Field k] [Infinite k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R] {n : ℕ}

theorem homogeneous_eq_zero_of_aeval_mem_pow_succ {x : Fin n → R} (hspan : Ideal.span (Set.range x) = maximalIdeal R)
    (hdim : (n : WithBot ℕ∞) ≤ ringKrullDim R) {F : MvPolynomial (Fin n) k} {d : ℕ}
    (hF : F.IsHomogeneous d) (hmem : aeval x F ∈ maximalIdeal R ^ (d + 1)) : F = 0 := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v : Fin n → k, eval v F ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (IsHomogeneous.funext hF (isHomogeneous_zero _ _ d) (by simpa using h))
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  ·
    have hC : F = C (coeff 0 F) := by
      ext α
      by_cases hα : α = 0
      · subst hα; simp
      · rw [coeff_C, if_neg (Ne.symm hα)]
        by_contra h
        have := hF h
        apply hα
        rw [← Finsupp.degree_eq_zero_iff, Finsupp.degree_eq_weight_one]; exact this
    have hc : coeff 0 F ≠ 0 := by
      intro h; apply hv; rw [hC, h]; simp
    rw [hC, aeval_C, zero_add, pow_one] at hmem
    exact (mem_maximalIdeal _).1 hmem ((isUnit_iff_ne_zero.2 hc).map _)

  have h0 : eval (0 : Fin n → k) F = 0 := by
    have h := aeval_homogeneous_on_line (A := k) hF v 0
    simp only [mul_zero, zero_pow hd.ne'] at h
    simpa using h
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (by rw [show v = 0 from _root_.funext h]; exact h0)
  set a := v i0 with ha
  let g : Fin n → R := fun j => algebraMap k R a * x j - algebraMap k R (v j) * x i0
  let S : Finset R := (Finset.univ.erase i0).image g
  let J : Ideal R := Ideal.span (S : Set R)
  have hJm : J ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    intro r hr
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
    exact sub_mem (Ideal.mul_mem_left _ _ (hxm j)) (Ideal.mul_mem_left _ _ (hxm i0))
  let π := Ideal.Quotient.mkₐ k J
  set y := π (x i0) with hy
  have hπx : ∀ j, π (x j) = algebraMap k (R ⧸ J) (v j / a) * y := by
    intro j
    by_cases hj : j = i0
    · subst hj; rw [div_self hi0, map_one, one_mul]
    · have hg : π (g j) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem g (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)))
      simp only [g, map_sub, map_mul, AlgHom.commutes] at hg
      have e1 : algebraMap k (R ⧸ J) a * π (x j) = algebraMap k (R ⧸ J) (v j) * y := sub_eq_zero.1 hg
      calc π (x j) = algebraMap k (R ⧸ J) (a⁻¹ * a) * π (x j) := by
              rw [inv_mul_cancel₀ hi0, map_one, one_mul]
        _ = algebraMap k (R ⧸ J) a⁻¹ * (algebraMap k (R ⧸ J) a * π (x j)) := by rw [map_mul, mul_assoc]
        _ = _ := by rw [e1, div_eq_mul_inv, mul_comm (v j), map_mul, mul_assoc]
  have hmbar : (maximalIdeal R).map π = Ideal.span {y} := by
    rw [← hspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hπx j]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨x i0, ⟨i0, rfl⟩, rfl⟩
  have hne' : eval (fun j => v j / a) F ≠ 0 := by
    have h := aeval_homogeneous_on_line (A := k) hF v a⁻¹
    have h' : eval (fun j => v j / a) F = eval v F * a⁻¹ ^ d := by
      simpa [div_eq_mul_inv] using h
    rw [h']
    exact mul_ne_zero hv (pow_ne_zero _ (inv_ne_zero hi0))
  have hFy : π (aeval x F) = algebraMap k (R ⧸ J) (eval (fun j => v j / a) F) * y ^ d := by
    have hfun : (fun i => π (x i)) = fun j => algebraMap k (R ⧸ J) (v j / a) * y := _root_.funext hπx
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hfun, aeval_homogeneous_on_line hF]
  have hyd : y ^ d ∈ ((maximalIdeal R).map π) ^ (d + 1) := by
    have h1 : π (aeval x F) ∈ ((maximalIdeal R).map π) ^ (d + 1) := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hmem
    rw [hFy] at h1
    have := Ideal.mul_mem_left _ (algebraMap k (R ⧸ J) (eval (fun j => v j / a) F)⁻¹) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
  have hle : ((maximalIdeal R).map π) ^ d ≤ ((maximalIdeal R).map π) ^ (d + 1) := by
    calc ((maximalIdeal R).map π) ^ d = Ideal.span {y ^ d} := by rw [hmbar, Ideal.span_singleton_pow]
      _ ≤ _ := (Ideal.span_singleton_le_iff_mem _).2 hyd
  have hker : Ideal.comap π ⊥ = J := by
    rw [← RingHom.ker_eq_comap_bot]; exact Ideal.Quotient.mkₐ_ker k J
  have hsup : maximalIdeal R ^ d ≤ J ⊔ maximalIdeal R • maximalIdeal R ^ d := by
    intro z hz
    have h1 : π z ∈ ((maximalIdeal R).map π) ^ (d + 1) :=
      hle (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hz)
    rw [← Ideal.map_pow] at h1
    have h2 : z ∈ ((maximalIdeal R ^ (d + 1)).map π).comap π := Ideal.mem_comap.2 h1
    rw [Ideal.comap_map_of_surjective _ (Ideal.Quotient.mkₐ_surjective k J), hker] at h2
    rw [smul_eq_mul, ← pow_succ', sup_comm]
    exact h2
  have hmd : maximalIdeal R ^ d ≤ J :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥) hsup
  have hmin : maximalIdeal R ∈ (Ideal.span (S : Set R)).minimalPrimes := by
    refine ⟨⟨inferInstance, hJm⟩, fun q hq _ => ?_⟩
    have := hq.1
    exact Ideal.IsPrime.le_of_pow_le (hmd.trans hq.2)
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : S.card ≤ n - 1 := by
    calc S.card ≤ (Finset.univ.erase i0).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact i0.elim0)
  have key : (n : WithBot ℕ∞) ≤ ((S.card : ℕ∞) : WithBot ℕ∞) := by
    calc (n : WithBot ℕ∞) ≤ ringKrullDim R := hdim
      _ = ((maximalIdeal R).height : WithBot ℕ∞) := IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
      _ ≤ ((S.card : ℕ∞) : WithBot ℕ∞) := WithBot.coe_le_coe.2 hh
  have : n ≤ S.card := by exact_mod_cast key
  omega

theorem low_coeff_eq_zero_of_aeval_mem_pow {x : Fin n → R} (hspan : Ideal.span (Set.range x) = maximalIdeal R)
    (hdim : (n : WithBot ℕ∞) ≤ ringKrullDim R) (N : ℕ) (P : MvPolynomial (Fin n) k)
    (hP : aeval x P ∈ maximalIdeal R ^ N) : ∀ α : Fin n →₀ ℕ, α.degree < N → coeff α P = 0 := by
  have hxm : ∀ i, x i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  suffices h : ∀ d, d ≤ N → ∀ α : Fin n →₀ ℕ, α.degree < d → coeff α P = 0 from
    fun α hα => h N le_rfl α hα
  intro d
  induction d with
  | zero => intro _ α h; exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro hd α hα
    have ih' := ih (Nat.le_of_succ_le hd)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hα with h | h
    · exact ih' α h
    · have hH : (homogeneousComponent d P).IsHomogeneous d := homogeneousComponent_isHomogeneous d P
      have hrest : aeval x (P - homogeneousComponent d P) ∈ maximalIdeal R ^ (d + 1) := by
        apply aeval_mem_pow_of_low_coeff_eq_zero hxm
        intro β hβ
        rw [AddMonoidAlgebra.coeff_sub_apply, coeff_homogeneousComponent]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hβ with h' | h'
        · rw [if_neg h'.ne, ih' β h', sub_zero]
        · rw [if_pos h', sub_self]
      have hHm : aeval x (homogeneousComponent d P) ∈ maximalIdeal R ^ (d + 1) := by
        have := sub_mem (Ideal.pow_le_pow_right hd hP) hrest
        rwa [map_sub, sub_sub_cancel] at this
      have h0 := homogeneous_eq_zero_of_aeval_mem_pow_succ hspan hdim hH hHm
      have := congrArg (coeff α) h0
      rwa [coeff_homogeneousComponent, if_pos h, MvPolynomial.coeff_zero_apply] at this

end Gr

end Foliation.AllRanks.Local.GoodLocus
