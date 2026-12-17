import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.GaloisCharts.WeightedOrderStatements

namespace Foliation.Curves.GaloisCharts

open MvPolynomial

universe u

theorem eval_mul_const_of_isHomogeneous {R : Type*} [CommRing R] {n d : ℕ} {P : MvPolynomial (Fin n) R}
    (hP : P.IsHomogeneous d) (c : Fin n → R) (t : R) :
    eval (fun i => c i * t) P = t ^ d * eval c P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [eval_monomial, eval_monomial]
  have hdeg : (s.sum fun _ e => e) = d := by
    have := hP (mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have : (s.prod fun i e => (c i * t) ^ e) = t ^ d * s.prod fun i e => c i ^ e := by
    unfold Finsupp.prod
    simp only [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
    congr 2
  rw [this]; ring

theorem ideal_sup_pow_succ_le_sup_pow_succ {R : Type*} [CommRing R] (J K : Ideal R) (e : ℕ) :
    (J ⊔ K) ^ (e + 1) ≤ J ⊔ K ^ (e + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ (J ⊔ K) (e + 1), pow_succ K (e + 1)]
    refine le_trans (Ideal.mul_mono_left ih) ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    have h1 : J * J ≤ J := Ideal.mul_le_right
    have h2 : J * K ≤ J := Ideal.mul_le_left
    have h3 : K ^ (e + 1) * J ≤ J := Ideal.mul_le_right
    have h4 : J ≤ J ⊔ K ^ (e + 1) * K := le_sup_left
    have h5 : K ^ (e + 1) * K ≤ J ⊔ K ^ (e + 1) * K := le_sup_right
    exact sup_le (sup_le (h1.trans h4) (h2.trans h4)) (sup_le (h3.trans h4) h5)

theorem associatedGradedIsPolynomial : AssociatedGradedIsPolynomial.{u} := by
  intro R _ _ M hM hinf n y hspan hht d P hP hPM s
  by_contra hs
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  set q := Ideal.Quotient.mk M with hq
  set Pb := P.map q with hPb
  have hPb0 : Pb ≠ 0 := by
    intro h0
    apply hs
    have := congrArg (coeff s) h0
    rwa [hPb, coeff_map, MvPolynomial.coeff_zero_apply, hq, Ideal.Quotient.eq_zero_iff_mem] at this
  have hPbh : Pb.IsHomogeneous d := hP.map q
  rcases Nat.eq_zero_or_pos d with hd | hd
  ·
    subst hd
    have hPC : P = C (coeff 0 P) := by
      by_cases hP0 : P = 0
      · rw [hP0]; simp
      · exact totalDegree_eq_zero_iff_eq_C.1 (hP.totalDegree hP0)
    rw [hPC, eval_C, zero_add, pow_one] at hPM
    apply hs
    rw [hPC, coeff_C]
    split_ifs
    · exact hPM
    · exact M.zero_mem

  obtain ⟨v, hv⟩ : ∃ v : Fin n → R ⧸ M, eval v Pb ≠ 0 := by
    by_contra h
    push Not at h
    exact hPb0 (MvPolynomial.funext (fun v => by rw [h v, map_zero]))
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    have hv0 : v = fun i => v i * 0 := _root_.funext (fun i => by rw [h i, mul_zero])
    rw [hv0, eval_mul_const_of_isHomogeneous hPbh, zero_pow (by omega), zero_mul]
  set u : Fin n → R ⧸ M := fun i => v i * (v j)⁻¹ with hu
  have huj : u j = 1 := mul_inv_cancel₀ hj
  have hu0 : eval u Pb ≠ 0 := by
    rw [hu, eval_mul_const_of_isHomogeneous hPbh]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) hv
  classical
  let c : Fin n → R := fun i => if i = j then 1 else (Ideal.Quotient.mk_surjective (u i)).choose
  have hc : ∀ i, q (c i) = u i := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [c, huj, map_one]
    · simp only [c, if_neg hij]; exact (Ideal.Quotient.mk_surjective (u i)).choose_spec
  have hcj : c j = 1 := by simp [c]
  have hPc : eval c P ∉ M := by
    intro hmem
    apply hu0
    have : q (eval c P) = eval u Pb := by
      rw [hPb, eval_map, show eval c P = eval₂ (RingHom.id R) c P from rfl, eval₂_comp_left,
        RingHom.comp_id, show (q ∘ c) = u from _root_.funext hc]
    rw [← this, hq, Ideal.Quotient.eq_zero_iff_mem]; exact hmem

  set S : Finset R := (Finset.univ.erase j).image (fun i => y i - c i * y j) with hS
  set J : Ideal R := Ideal.span (S : Set R) with hJ
  have hJmem : ∀ i, y i - c i * y j ∈ J := by
    intro i
    by_cases hij : i = j
    · subst hij; rw [hcj, one_mul, sub_self]; exact J.zero_mem
    · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩, rfl⟩))
  have hyM : ∀ i, y i ∈ M := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hJM : J ≤ M := by
    rw [hJ, Ideal.span_le]
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact M.sub_mem (hyM i) (M.mul_mem_left _ (hyM j))
  have hMle : M ≤ J ⊔ Ideal.span {y j} := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have : y i = (y i - c i * y j) + c i * y j := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (hJmem i))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

  have hcong : eval y P - y j ^ d * eval c P ∈ J := by
    rw [← eval_mul_const_of_isHomogeneous hP c (y j), ← Ideal.Quotient.eq]
    have e1 : ∀ z : Fin n → R, Ideal.Quotient.mk J (eval z P) =
        eval₂ (Ideal.Quotient.mk J) (Ideal.Quotient.mk J ∘ z) P := fun z => by
      rw [show eval z P = eval₂ (RingHom.id R) z P from rfl, eval₂_comp_left, RingHom.comp_id]
    rw [e1, e1]
    congr 1
    funext i
    simp only [Function.comp]
    rw [Ideal.Quotient.eq]; exact hJmem i

  have hPJ : eval y P ∈ J ⊔ Ideal.span {y j ^ (d + 1)} := by
    have h1 : M ^ (d + 1) ≤ J ⊔ Ideal.span {y j} ^ (d + 1) :=
      le_trans (Ideal.pow_right_mono hMle _) (ideal_sup_pow_succ_le_sup_pow_succ J _ d)
    rw [Ideal.span_singleton_pow] at h1
    exact h1 hPM
  obtain ⟨a1, ha1, b1, hb1, hab⟩ := Submodule.mem_sup.1 hPJ
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hb1
  have hkey : y j ^ d * (eval c P - y j * t) ∈ J := by
    have : y j ^ d * (eval c P - y j * t) = -(eval y P - y j ^ d * eval c P) + a1 := by
      rw [← hab]; ring
    rw [this]; exact J.add_mem (J.neg_mem hcong) ha1
  have hnotM : eval c P - y j * t ∉ M := by
    intro h
    exact hPc (by have := M.add_mem h (M.mul_mem_right t (hyM j)); rwa [sub_add_cancel] at this)

  have hmin : M ∈ J.minimalPrimes := by
    refine ⟨⟨hM.isPrime, hJM⟩, fun Q hQ hQM => ?_⟩
    have hQp := hQ.1
    have hyjQ : y j ∈ Q := by
      have := hQ.2 hkey
      rcases hQp.mem_or_mem this with h | h
      · exact hQp.mem_of_pow_mem _ h
      · exact absurd (hQM h) hnotM
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have : y i = (y i - c i * y j) + c i * y j := by ring
    rw [this]
    exact Q.add_mem (hQ.2 (hJmem i)) (Q.mul_mem_left _ hyjQ)
  have hle := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : S.card ≤ n - 1 := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hn : 0 < n := Fin.pos j
  have := le_trans hht hle
  have h2 : ((n : ℕ) : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := le_trans this (by exact_mod_cast hcard)
  norm_cast at h2
  omega

end Foliation.Curves.GaloisCharts
