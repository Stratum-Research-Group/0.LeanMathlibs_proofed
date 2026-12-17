import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open AdicCompletion

section

variable {S : Type u} [CommRing S] (t : S)

noncomputable abbrev evalVariable : MvPolynomial Unit S →+* S := MvPolynomial.eval fun _ => t

theorem map_idealOfVars_evalVariable :
    (MvPolynomial.idealOfVars Unit S).map (evalVariable t) = Ideal.span {t} := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp [evalVariable, eq_comm]

theorem idealOfVars_pow_le_comap_evalVariable (n : ℕ) :
    MvPolynomial.idealOfVars Unit S ^ n ≤ (Ideal.span {t} ^ n).comap (evalVariable t) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, map_idealOfVars_evalVariable]

noncomputable def evalAtCompletionLevel (n : ℕ) :
    AdicCompletion (MvPolynomial.idealOfVars Unit S) (MvPolynomial Unit S) →+*
      S ⧸ Ideal.span {t} ^ n :=
  (Ideal.quotientMap _ (evalVariable t) (idealOfVars_pow_le_comap_evalVariable t n)).comp
    (evalₐ (MvPolynomial.idealOfVars Unit S) n).toRingHom

theorem factorPow_comp_evalAtCompletionLevel {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {t}) hle).comp (evalAtCompletionLevel t n) = evalAtCompletionLevel t m := by
  ext x
  obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [evalAtCompletionLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  have h : y.val m - y.val n ∈ MvPolynomial.idealOfVars Unit S ^ m := by
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using y.prop hle
  have h' := idealOfVars_pow_le_comap_evalVariable t m (neg_mem h)
  simpa using h'

noncomputable def evalAtCompletion :
    AdicCompletion (MvPolynomial.idealOfVars Unit S) (MvPolynomial Unit S) →+* ParameterCompletion S t :=
  liftRingHom (Ideal.span {t}) (evalAtCompletionLevel t) (factorPow_comp_evalAtCompletionLevel t)

theorem evalAtCompletion_algebraMap (p : MvPolynomial Unit S) :
    evalAtCompletion t (algebraMap _ _ p) = algebraMap S (ParameterCompletion S t) (evalVariable t p) := by
  refine ext_evalₐ fun n => ?_
  simp [evalAtCompletion, evalₐ_liftRingHom, evalAtCompletionLevel, AdicCompletion.algebraMap_apply, evalₐ_of]

theorem evalAtCompletion_surjective : Function.Surjective (evalAtCompletion t) := by
  intro x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  have hd : ∀ i, ∃ a : S, a * t ^ i = s.val (i + 1) - s.val i := by
    intro i
    have h : s.val i - s.val (i + 1) ∈ Ideal.span {t} ^ i := by
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using s.prop (Nat.le_succ i)
    rw [Ideal.span_singleton_pow] at h
    exact Ideal.mem_span_singleton'.mp (by simpa using neg_mem h)
  choose a ha using hd
  let P : ℕ → MvPolynomial Unit S := fun n =>
    MvPolynomial.C (s.val 0) + ∑ i ∈ Finset.range n, MvPolynomial.C (a i) * MvPolynomial.X () ^ i
  have hP : IsAdicCauchy (MvPolynomial.idealOfVars Unit S) (MvPolynomial Unit S) P := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have e : P m - P n = -∑ i ∈ Finset.Ico m n, MvPolynomial.C (a i) * MvPolynomial.X () ^ i := by
      simp only [P]
      rw [← Finset.sum_range_add_sum_Ico _ hmn]
      ring
    rw [e]
    refine neg_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ ?_)
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self ())) i)
  let y : AdicCauchySequence (MvPolynomial.idealOfVars Unit S) (MvPolynomial Unit S) :=
    ⟨P, fun {_ _} h => hP h⟩
  refine ⟨AdicCompletion.mk _ _ y, ext_evalₐ fun n => ?_⟩
  have hev : evalVariable t (P n) = s.val n := by
    simp only [P, evalVariable, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    rw [Finset.sum_congr rfl fun i _ => ha i, Finset.sum_range_sub (fun i => s.val i) n]
    ring
  simp only [evalAtCompletion, evalₐ_liftRingHom, evalAtCompletionLevel, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [evalₐ_mk, evalₐ_mk, Ideal.quotientMap_mk]
  exact congrArg _ hev

end

theorem isNoetherianRing_adicCompletion_span_singleton : ParameterCompletionNoetherian.{u} := by
  intro S _ _ t
  have : IsNoetherianRing (AdicCompletion (MvPolynomial.idealOfVars Unit S) (MvPolynomial Unit S)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv Unit S).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ (evalAtCompletion t) (evalAtCompletion_surjective t)

end Desingularization.FunctorialResolution.FormalTubes
