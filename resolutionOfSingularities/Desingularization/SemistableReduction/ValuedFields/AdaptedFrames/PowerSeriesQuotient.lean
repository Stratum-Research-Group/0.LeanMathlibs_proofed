import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdditiveShift
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

abbrev inclusion (n : ℕ) : Ideal E⟦X⟧ := Ideal.span {X ^ n}

abbrev quotientMk (n : ℕ) : E⟦X⟧ →ₐ[E] E⟦X⟧ ⧸ inclusion (E := E) n := Ideal.Quotient.mkₐ E (inclusion (E := E) n)

theorem mk_eq_zero_iff (n : ℕ) (f : E⟦X⟧) :
    quotientMk (E := E) n f = 0 ↔ ∀ m < n, coeff m f = 0 := by
  rw [quotientMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]

theorem mk_eq_sum_X_pow (n : ℕ) (f : E⟦X⟧) :
    quotientMk (E := E) n f =
      ∑ m ∈ Finset.range n, coeff m f • quotientMk (E := E) n (X ^ m) := by
  classical
  have h : quotientMk (E := E) n (f - ∑ m ∈ Finset.range n, coeff m f • X ^ m) = 0 := by
    rw [mk_eq_zero_iff]
    intro m' hm'
    rw [map_sub, map_sum]
    simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.2 hm']
  rw [map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]

theorem linearIndependent_mk_X_pow (n : ℕ) :
    LinearIndependent E (fun m : Fin n => quotientMk (E := E) n (X ^ (m : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h : quotientMk (E := E) n (∑ m : Fin n, c m • X ^ (m : ℕ)) = 0 := by
    rw [map_sum]; simpa only [map_smul, map_pow] using hc
  have := (mk_eq_zero_iff n _).1 h m m.2
  rw [map_sum] at this
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single m (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm))])
    (by simp)] at this
  simpa using this

theorem span_mk_X_pow_eq_top (n : ℕ) :
    ⊤ ≤ span E (Set.range fun m : Fin n => quotientMk (E := E) n (X ^ (m : ℕ))) := by
  intro q _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (inclusion (E := E) n) q
  rw [mk_eq_sum_X_pow, ← Fin.sum_univ_eq_sum_range (fun m => coeff m f • quotientMk (E := E) n (X ^ m)) n]
  exact sum_mem fun m _ => smul_mem _ _ (subset_span ⟨m, rfl⟩)

theorem finiteDimensional_quotient (n : ℕ) : FiniteDimensional E (E⟦X⟧ ⧸ inclusion (E := E) n) :=
  Module.Finite.of_basis (Basis.mk (linearIndependent_mk_X_pow n) (span_mk_X_pow_eq_top n))

theorem finrank_quotient (n : ℕ) : finrank E (E⟦X⟧ ⧸ inclusion (E := E) n) = n := by
  rw [finrank_eq_card_basis (Basis.mk (linearIndependent_mk_X_pow n) (span_mk_X_pow_eq_top n)), Fintype.card_fin]

theorem powerSeries_basis_expansion {s : ℕ} (α : Fin s → E⟦X⟧) (hadd : ∀ j, additiveShift p (α j))
    (hα : LinearIndependent E α) :
    LinearIndependent E (baseMonomial p α) := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  let fl : ℕ → (Fin s → E) →ₗ[E] E := fun n => ∑ j, (coeff n (α j)) • LinearMap.proj j
  have hfl : ∀ n c, fl n c = coeff n (∑ j, c j • α j) := by
    intro n c; simp [fl, map_sum, mul_comm]
  obtain ⟨Fn, hFn⟩ := exists_finset_separating fl (fun c hc => by
    have h0 : ∑ j, c j • α j = 0 := by
      ext n; rw [← hfl]; simpa using hc n
    funext j
    exact Fintype.linearIndependent_iff.1 hα c h0 j)
  set K := Fn.sup id + 1 with hK
  have hFK : ∀ n ∈ Fn, n < p ^ K := fun n hn =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by have := Nat.lt_pow_self (n := K) hp1; omega)
  have hfd := finiteDimensional_quotient (E := E) (p ^ K)
  have hnt : Nontrivial (E⟦X⟧ ⧸ inclusion (E := E) (p ^ K)) := by
    refine nontrivial_of_ne (quotientMk (E := E) (p ^ K) 1) 0 ?_
    rw [Ne, mk_eq_zero_iff]
    intro h
    have := h 0 (pow_pos (Fact.out : p.Prime).pos K)
    simp at this
  have hch : CharP (E⟦X⟧ ⧸ inclusion (E := E) (p ^ K)) p :=
    charP_of_injective_algebraMap (R := E) (A := E⟦X⟧ ⧸ inclusion (E := E) (p ^ K))
      (algebraMap E _).injective p
  let V : Submodule E (E⟦X⟧ ⧸ inclusion (E := E) (p ^ K)) :=
    span E (Set.range fun e : Fin K => quotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ)))
  have hVi : LinearIndependent E (fun e : Fin K => quotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) := by
    have := (linearIndependent_mk_X_pow (E := E) (p ^ K)).comp (fun e : Fin K => (⟨p ^ (e : ℕ),
      Nat.pow_lt_pow_right hp1 e.2⟩ : Fin (p ^ K))) (by
        intro a b h
        have := congrArg Fin.val h
        exact Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le this))
    exact this
  have hVdim : finrank E V = K := by rw [finrank_span_eq_card hVi, Fintype.card_fin]
  have hXV : quotientMk (E := E) (p ^ K) X ∈ V := subset_span ⟨⟨0, by omega⟩, by simp⟩
  have hVp : ∀ x ∈ V, x ^ p ∈ V := by
    intro x hx
    have := pow_mem_span_image p hx
    refine span_le.2 ?_ this
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    show (quotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) ^ p ∈ V
    rw [← map_pow, ← pow_mul, ← pow_succ]
    by_cases he : (e : ℕ) + 1 < K
    · exact subset_span ⟨⟨(e : ℕ) + 1, he⟩, rfl⟩
    · have : (e : ℕ) + 1 = K := by have := e.2; omega
      rw [this]
      have h0 : quotientMk (E := E) (p ^ K) (X ^ p ^ K) = 0 := by
        rw [mk_eq_zero_iff]
        intro m hm
        rw [coeff_X_pow, if_neg (by omega)]
      rw [h0]; exact zero_mem _
  have hgen : Algebra.adjoin E (V : Set (E⟦X⟧ ⧸ inclusion (E := E) (p ^ K))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (inclusion (E := E) (p ^ K)) q
    show quotientMk (E := E) (p ^ K) f ∈ _
    rw [mk_eq_sum_X_pow]
    refine Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ ?_ _
    rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hXV) _
  have hdim : finrank E (E⟦X⟧ ⧸ inclusion (E := E) (p ^ K)) = p ^ finrank E V := by
    rw [finrank_quotient, hVdim]
  let β : Fin s → E⟦X⟧ ⧸ inclusion (E := E) (p ^ K) := fun j => quotientMk (E := E) (p ^ K) (α j)
  have hβV : ∀ j, β j ∈ V := by
    intro j
    show quotientMk (E := E) (p ^ K) (α j) ∈ V
    rw [mk_eq_sum_X_pow]
    refine sum_mem fun m hm => ?_
    by_cases hc : coeff m (α j) = 0
    · rw [hc, zero_smul]; exact zero_mem _
    · obtain ⟨e, rfl⟩ := hadd j m hc
      have he : e < K := (Nat.pow_lt_pow_iff_right hp1).1 (Finset.mem_range.1 hm)
      exact smul_mem _ _ (subset_span ⟨⟨e, he⟩, rfl⟩)
  have hβi : LinearIndependent E β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : quotientMk (E := E) (p ^ K) (∑ j, c j • α j) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hc
    have h2 := (mk_eq_zero_iff _ _).1 h1
    have h3 : ∀ n ∈ Fn, fl n c = 0 := fun n hn => by rw [hfl]; exact h2 n (hFK n hn)
    exact fun j => congrFun (hFn c h3) j
  have hb := orderedMonomials_model p V hVp hgen hdim β hβV hβi
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc k
  apply hb c
  have := congrArg (quotientMk (E := E) (p ^ K)) hc
  rw [map_sum, map_zero] at this
  simpa only [map_smul, baseMonomial, map_prod, map_pow] using this

end
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
