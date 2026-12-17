import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {N : Type u} [CommRing N] [Algebra kk N]

theorem exists_sub_algebraMap_mem_of_aeval_mem [IsAlgClosed kk] (q : Ideal N) (hq : q.IsPrime) (x : N) :
    ∀ (n : ℕ) (p : kk[X]), p.natDegree = n → p ≠ 0 → aeval x p ∈ q → ∃ μ : kk, x - algebraMap kk N μ ∈ q := by
  intro n
  induction n with
  | zero =>
    intro p hn hp h
    rw [eq_C_of_natDegree_eq_zero hn, aeval_C] at h
    have hc : p.coeff 0 ≠ 0 := fun h0 => hp (by rw [eq_C_of_natDegree_eq_zero hn, h0, C_0])
    exact absurd (q.eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr hc).map (algebraMap kk N))) hq.ne_top
  | succ n ih =>
    intro p hn hp h
    have hdeg : p.degree ≠ 0 := by
      rw [degree_eq_natDegree hp, hn]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p hdeg
    have hfac : (X - C μ) * (p /ₘ (X - C μ)) = p := mul_divByMonic_eq_iff_isRoot.mpr hμ
    have hr0 : p /ₘ (X - C μ) ≠ 0 := fun h0 => hp (by rw [← hfac, h0, mul_zero])
    have hrd : (p /ₘ (X - C μ)).natDegree = n := by
      rw [natDegree_divByMonic p (monic_X_sub_C μ), natDegree_X_sub_C, hn]; rfl
    rw [← hfac, map_mul, map_sub, aeval_X, aeval_C] at h
    rcases hq.mem_or_mem h with h1 | h1
    · exact ⟨μ, h1⟩
    · exact ih _ hrd hr0 h1

theorem exists_eval₂_eq_zero_coeff_coeff_zero_ne_zero [IsDomain N] (t x : N) (ht : t ≠ 0) :
    ∀ (d : ℕ) (Q : kk[X][X]) (j : ℕ), Q.coeff j ≠ 0 → (Q.coeff j).natDegree = d →
      eval₂ ((aeval t : kk[X] →ₐ[kk] N) : kk[X] →+* N) x Q = 0 →
      ∃ Q' : kk[X][X], eval₂ ((aeval t : kk[X] →ₐ[kk] N) : kk[X] →+* N) x Q' = 0 ∧ ∃ i, (Q'.coeff i).coeff 0 ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro Q j hj hd h
    refine ⟨Q, h, j, fun h0 => hj ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
  | succ d ih =>
    intro Q j hj hd h
    by_cases hex : ∃ i, (Q.coeff i).coeff 0 ≠ 0
    · exact ⟨Q, h, hex⟩
    · push_neg at hex
      have hdvd : C (X : kk[X]) ∣ Q := (C_dvd_iff_dvd_coeff _ _).mpr fun i => X_dvd_iff.mpr (hex i)
      obtain ⟨Q₁, hQ₁⟩ := hdvd
      have hcj : Q.coeff j = X * Q₁.coeff j := by rw [hQ₁, coeff_C_mul]
      have hj1 : Q₁.coeff j ≠ 0 := fun h0 => hj (by rw [hcj, h0, mul_zero])
      have hd1 : (Q₁.coeff j).natDegree = d := by
        have := hd
        rw [hcj, natDegree_X_mul hj1] at this
        exact Nat.succ_injective this
      refine ih Q₁ j hj1 hd1 ?_
      rw [hQ₁, eval₂_mul, eval₂_C] at h
      have ht' : ((aeval t : kk[X] →ₐ[kk] N) : kk[X] →+* N) X = t := aeval_X t
      rw [ht'] at h
      exact (mul_eq_zero.mp h).resolve_left ht

theorem exists_sub_algebraMap_mem_prime_of_eval₂_eq_zero [IsAlgClosed kk] [IsDomain N] (t x : N) (ht : t ≠ 0) (Q : kk[X][X]) (hQ : Q ≠ 0)
    (h : eval₂ ((aeval t : kk[X] →ₐ[kk] N) : kk[X] →+* N) x Q = 0) (q : Ideal N) (hq : q.IsPrime) (htq : t ∈ q) :
    ∃ μ : kk, x - algebraMap kk N μ ∈ q := by
  obtain ⟨j, hj⟩ : ∃ j, Q.coeff j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hQ (Polynomial.ext fun i => by rw [hcon i, coeff_zero])
  obtain ⟨Q', hQ', i, hi⟩ := exists_eval₂_eq_zero_coeff_coeff_zero_ne_zero t x ht _ Q j hj rfl h
  set ε : kk[X] →+* kk := evalRingHom 0 with hε
  have hp0 : Q'.map ε ≠ 0 := fun h0 => hi (by
    have := congrArg (fun r => r.coeff i) h0
    simpa [coeff_map, hε, coeff_zero_eq_eval_zero] using this)
  refine exists_sub_algebraMap_mem_of_aeval_mem q hq x _ (Q'.map ε) rfl hp0 ?_
  have hcomp : (Ideal.Quotient.mk q).comp ((aeval t : kk[X] →ₐ[kk] N) : kk[X] →+* N) =
      (Ideal.Quotient.mk q).comp ((algebraMap kk N).comp ε) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [hε]
    · simp [hε, Ideal.Quotient.eq_zero_iff_mem.mpr htq]
  rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_def, eval₂_map, hom_eval₂, ← hcomp, ← hom_eval₂, hQ', map_zero]

end
end Desingularization.SemistableReduction.LevelSubrings
