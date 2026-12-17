import LargeCharacteristic.Excellent.Defs

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

private lemma completionFacts_map_pow {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    (MvPolynomial.idealOfVars (Fin e) O ^ n).map (MvPolynomial.aeval t) = maximalIdeal O ^ n := by
  rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← ht, ← Set.range_comp]
  congr 3
  ext i
  simp

private lemma completionFacts_le_comap {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    MvPolynomial.idealOfVars (Fin e) O ^ n ≤
      (maximalIdeal O ^ n).comap (MvPolynomial.aeval t).toRingHom := by
  intro x hx
  rw [Ideal.mem_comap, ← completionFacts_map_pow O t ht n]
  exact Ideal.mem_map_of_mem _ hx

private def completionFacts_level {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) :
    MvPowerSeries (Fin e) O →+* O ⧸ maximalIdeal O ^ n :=
  (Ideal.quotientMap (maximalIdeal O ^ n) (MvPolynomial.aeval t).toRingHom
    (completionFacts_le_comap O t ht n)).comp (MvPowerSeries.truncTotalAlgHom (Fin e) O n).toRingHom

private lemma completionFacts_level_apply {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) (n : ℕ) (f : MvPowerSeries (Fin e) O) :
    completionFacts_level O t ht n f =
      Ideal.Quotient.mk _ (MvPolynomial.aeval t (MvPowerSeries.truncTotal n f)) := by
  simp [completionFacts_level]

private lemma completionFacts_level_compat {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal O) hle).comp (completionFacts_level O t ht n) =
      completionFacts_level O t ht k := by
  ext f
  rw [RingHom.comp_apply, completionFacts_level_apply, completionFacts_level_apply,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact completionFacts_le_comap O t ht k
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl f)

private def completionFacts_map {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) :
    MvPowerSeries (Fin e) O →+* AdicCompletion (maximalIdeal O) O :=
  AdicCompletion.liftRingHom (maximalIdeal O) (completionFacts_level O t ht)
    (fun hle ↦ completionFacts_level_compat O t ht hle)

private lemma completionFacts_map_surjective {e : ℕ} (t : Fin e → O)
    (ht : Ideal.span (Set.range t) = maximalIdeal O) :
    Function.Surjective (completionFacts_map O t ht) := by
  intro a
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal O) O a
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := O) t) :=
    fun b ↦ ⟨MvPolynomial.C b, by simp⟩
  have hP : ∀ n, ∃ P ∈ MvPolynomial.idealOfVars (Fin e) O ^ n,
      MvPolynomial.aeval t P = c.val (n + 1) - c.val n := by
    intro n
    have h1 : c.val (n + 1) - c.val n ∈ maximalIdeal O ^ n := by
      have h2 := c.property (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h2
      rw [← neg_sub]
      exact neg_mem h2
    rw [← completionFacts_map_pow O t ht n] at h1
    obtain ⟨P, hP, hPe⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    exact ⟨P, hP, hPe⟩
  choose P hPmem hPeval using hP
  let Q : ℕ → MvPolynomial (Fin e) O :=
    fun n ↦ MvPolynomial.C (c.val 0) + ∑ i ∈ Finset.range n, P i
  have hQsucc : ∀ n, Q (n + 1) = Q n + P n := by
    intro n
    simp only [Q, Finset.sum_range_succ, add_assoc]
  have hQeval : ∀ n, MvPolynomial.aeval t (Q n) = c.val n := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih => rw [hQsucc, map_add, ih, hPeval]; ring
  have hQ : ∀ n, Q n ≡ Q (n + 1)
      [SMOD (MvPolynomial.idealOfVars (Fin e) O ^ n • ⊤ : Submodule (MvPolynomial (Fin e) O)
        (MvPolynomial (Fin e) O))] := by
    intro n
    rw [SModEq.sub_mem, hQsucc, smul_eq_mul, Ideal.mul_top]
    have : Q n - (Q n + P n) = -P n := by ring
    rw [this]
    exact neg_mem (hPmem n)
  let q := AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ Q hQ)
  refine ⟨(MvPowerSeries.toAdicCompletionAlgEquiv (Fin e) O).symm q, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [completionFacts_map, AdicCompletion.evalₐ_liftRingHom, completionFacts_level_apply,
    AdicCompletion.evalₐ_mk, ← hQeval n, Ideal.Quotient.eq, ← map_sub]
  apply completionFacts_le_comap O t ht n
  have h3 := congrArg (fun x ↦ x.val n)
    ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin e) O).apply_symm_apply q)
  simp only [MvPowerSeries.toAdicCompletionAlgEquiv_apply,
    MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal, q] at h3
  have h4 := (Submodule.Quotient.eq _).mp h3
  simpa [smul_eq_mul, Ideal.mul_top] using h4

theorem completionFacts_isNoetherianRing :
    IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := by
  obtain ⟨e, t, ht⟩ :=
    (Submodule.fg_iff_exists_fin_generating_family).mp (maximalIdeal O).fg_of_isNoetherianRing
  exact isNoetherianRing_of_surjective _ _ (completionFacts_map O t ht)
    (completionFacts_map_surjective O t ht)

theorem completionFacts_isLocalRing : IsLocalRing (AdicCompletion (maximalIdeal O) O) := by
  infer_instance

theorem completionFacts_ringKrullDim :
    ringKrullDim (AdicCompletion (maximalIdeal O) O) = ringKrullDim O := by
  have := completionFacts_isNoetherianRing O
  have hlo : (maximalIdeal (AdicCompletion (maximalIdeal O) O)).LiesOver (maximalIdeal O) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap O (AdicCompletion (maximalIdeal O) O))).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal O)
    (maximalIdeal (AdicCompletion (maximalIdeal O) O))
  rw [← AdicCompletion.maximalIdeal_eq_map, Ideal.map_quotient_self, Ideal.height_bot,
    add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

theorem completionFacts_isRegularLocalRing_iff :
    IsRegularLocalRing (AdicCompletion (maximalIdeal O) O) ↔ IsRegularLocalRing O := by
  have := completionFacts_isNoetherianRing O
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, AdicCompletion.spanFinrank_maximalIdeal_eq,
    completionFacts_ringKrullDim O]

end Excellent

end LargeCharacteristic

end
