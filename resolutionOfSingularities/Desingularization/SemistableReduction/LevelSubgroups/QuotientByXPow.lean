import Desingularization.SemistableReduction.LevelSubgroups.AdditiveSeries
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

abbrev idealXPow (n : ℕ) : Ideal E⟦X⟧ := Ideal.span {X ^ n}

abbrev quotientXPowMk (n : ℕ) : E⟦X⟧ →ₐ[E] E⟦X⟧ ⧸ idealXPow (E := E) n := Ideal.Quotient.mkₐ E (idealXPow (E := E) n)

theorem quotientXPowMk_eq_zero_iff (n : ℕ) (f : E⟦X⟧) :
    quotientXPowMk (E := E) n f = 0 ↔ ∀ m < n, coeff m f = 0 := by
  rw [quotientXPowMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]

theorem quotientXPowMk_eq_sum (n : ℕ) (f : E⟦X⟧) :
    quotientXPowMk (E := E) n f =
      ∑ m ∈ Finset.range n, coeff m f • quotientXPowMk (E := E) n (X ^ m) := by
  classical
  have h : quotientXPowMk (E := E) n (f - ∑ m ∈ Finset.range n, coeff m f • X ^ m) = 0 := by
    rw [quotientXPowMk_eq_zero_iff]
    intro m' hm'
    rw [map_sub, map_sum]
    simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.2 hm']
  rw [map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]

theorem linearIndependent_quotientXPowMk_X_pow (n : ℕ) :
    LinearIndependent E (fun m : Fin n => quotientXPowMk (E := E) n (X ^ (m : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h : quotientXPowMk (E := E) n (∑ m : Fin n, c m • X ^ (m : ℕ)) = 0 := by
    rw [map_sum]; simpa only [map_smul, map_pow] using hc
  have := (quotientXPowMk_eq_zero_iff n _).1 h m m.2
  rw [map_sum] at this
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single m (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm))])
    (by simp)] at this
  simpa using this

theorem top_le_span_quotientXPowMk_X_pow (n : ℕ) :
    ⊤ ≤ span E (Set.range fun m : Fin n => quotientXPowMk (E := E) n (X ^ (m : ℕ))) := by
  intro q _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (idealXPow (E := E) n) q
  rw [quotientXPowMk_eq_sum, ← Fin.sum_univ_eq_sum_range (fun m => coeff m f • quotientXPowMk (E := E) n (X ^ m)) n]
  exact sum_mem fun m _ => smul_mem _ _ (subset_span ⟨m, rfl⟩)

theorem finiteDimensional_quotient_idealXPow (n : ℕ) : FiniteDimensional E (E⟦X⟧ ⧸ idealXPow (E := E) n) :=
  Module.Finite.of_basis (Basis.mk (linearIndependent_quotientXPowMk_X_pow n) (top_le_span_quotientXPowMk_X_pow n))

theorem finrank_quotient_idealXPow (n : ℕ) : finrank E (E⟦X⟧ ⧸ idealXPow (E := E) n) = n := by
  rw [finrank_eq_card_basis (Basis.mk (linearIndependent_quotientXPowMk_X_pow n) (top_le_span_quotientXPowMk_X_pow n)), Fintype.card_fin]

theorem linearIndependent_truncatedMonomials_of_isAdditiveSeries {s : ℕ} (α : Fin s → E⟦X⟧) (hadd : ∀ j, IsAdditiveSeries p (α j))
    (hα : LinearIndependent E α) :
    LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p α) := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  let fl : ℕ → (Fin s → E) →ₗ[E] E := fun n => ∑ j, (coeff n (α j)) • LinearMap.proj j
  have hfl : ∀ n c, fl n c = coeff n (∑ j, c j • α j) := by
    intro n c; simp [fl, map_sum, mul_comm]
  obtain ⟨Fn, hFn⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_finset_of_forall_apply_eq_zero fl (fun c hc => by
    have h0 : ∑ j, c j • α j = 0 := by
      ext n; rw [← hfl]; simpa using hc n
    funext j
    exact Fintype.linearIndependent_iff.1 hα c h0 j)
  set K := Fn.sup id + 1 with hK
  have hFK : ∀ n ∈ Fn, n < p ^ K := fun n hn =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by have := Nat.lt_pow_self (n := K) hp1; omega)
  have hfd := finiteDimensional_quotient_idealXPow (E := E) (p ^ K)
  have hnt : Nontrivial (E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K)) := by
    refine nontrivial_of_ne (quotientXPowMk (E := E) (p ^ K) 1) 0 ?_
    rw [Ne, quotientXPowMk_eq_zero_iff]
    intro h
    have := h 0 (pow_pos (Fact.out : p.Prime).pos K)
    simp at this
  have hch : CharP (E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K)) p :=
    charP_of_injective_algebraMap (R := E) (A := E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K))
      (algebraMap E _).injective p
  let V : Submodule E (E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K)) :=
    span E (Set.range fun e : Fin K => quotientXPowMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ)))
  have hVi : LinearIndependent E (fun e : Fin K => quotientXPowMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) := by
    have := (linearIndependent_quotientXPowMk_X_pow (E := E) (p ^ K)).comp (fun e : Fin K => (⟨p ^ (e : ℕ),
      Nat.pow_lt_pow_right hp1 e.2⟩ : Fin (p ^ K))) (by
        intro a b h
        have := congrArg Fin.val h
        exact Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le this))
    exact this
  have hVdim : finrank E V = K := by rw [finrank_span_eq_card hVi, Fintype.card_fin]
  have hXV : quotientXPowMk (E := E) (p ^ K) X ∈ V := subset_span ⟨⟨0, by omega⟩, by simp⟩
  have hVp : ∀ x ∈ V, x ^ p ∈ V := by
    intro x hx
    have := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_mem_span_image_pow p hx
    refine span_le.2 ?_ this
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    show (quotientXPowMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) ^ p ∈ V
    rw [← map_pow, ← pow_mul, ← pow_succ]
    by_cases he : (e : ℕ) + 1 < K
    · exact subset_span ⟨⟨(e : ℕ) + 1, he⟩, rfl⟩
    · have : (e : ℕ) + 1 = K := by have := e.2; omega
      rw [this]
      have h0 : quotientXPowMk (E := E) (p ^ K) (X ^ p ^ K) = 0 := by
        rw [quotientXPowMk_eq_zero_iff]
        intro m hm
        rw [coeff_X_pow, if_neg (by omega)]
      rw [h0]; exact zero_mem _
  have hgen : Algebra.adjoin E (V : Set (E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (idealXPow (E := E) (p ^ K)) q
    show quotientXPowMk (E := E) (p ^ K) f ∈ _
    rw [quotientXPowMk_eq_sum]
    refine Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ ?_ _
    rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hXV) _
  have hdim : finrank E (E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K)) = p ^ finrank E V := by
    rw [finrank_quotient_idealXPow, hVdim]
  let β : Fin s → E⟦X⟧ ⧸ idealXPow (E := E) (p ^ K) := fun j => quotientXPowMk (E := E) (p ^ K) (α j)
  have hβV : ∀ j, β j ∈ V := by
    intro j
    show quotientXPowMk (E := E) (p ^ K) (α j) ∈ V
    rw [quotientXPowMk_eq_sum]
    refine sum_mem fun m hm => ?_
    by_cases hc : coeff m (α j) = 0
    · rw [hc, zero_smul]; exact zero_mem _
    · obtain ⟨e, rfl⟩ := hadd j m hc
      have he : e < K := (Nat.pow_lt_pow_iff_right hp1).1 (Finset.mem_range.1 hm)
      exact smul_mem _ _ (subset_span ⟨⟨e, he⟩, rfl⟩)
  have hβi : LinearIndependent E β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : quotientXPowMk (E := E) (p ^ K) (∑ j, c j • α j) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hc
    have h2 := (quotientXPowMk_eq_zero_iff _ _).1 h1
    have h3 : ∀ n ∈ Fn, fl n c = 0 := fun n hn => by rw [hfl]; exact h2 n (hFK n hn)
    exact fun j => congrFun (hFn c h3) j
  have hb := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.linearIndependent_truncMonomial_of_mem_submodule p V hVp hgen hdim β hβV hβi
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc k
  apply hb c
  have := congrArg (quotientXPowMk (E := E) (p ^ K)) hc
  rw [map_sum, map_zero] at this
  simpa only [map_smul, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, map_prod, map_pow] using this

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
