import Desingularization.KummerCovers.ToricChart

open Polynomial IsLocalRing

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem regularParameters_monomialFactorization : ExistsUniformizerRootExtension.{u} := by
  intro O _ _ _ _ ϖ hϖ m hm
  set f : O[X] := X ^ m - C ϖ with hf
  have hmon : f.Monic := monic_X_pow_sub_C ϖ hm.ne'
  have hdeg : f.natDegree = m := natDegree_X_pow_sub_C _
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hmaxO : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hE : f.IsEisensteinAt (maximalIdeal O) := by
    refine hmon.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal O).ne_top (fun {n} hn => ?_) ?_
    · rw [hdeg] at hn
      rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg hn.ne]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp only [if_true, zero_sub, neg_mem_iff]; rw [hmaxO]; exact Ideal.mem_span_singleton_self ϖ
      · rw [if_neg h0.ne', sub_zero]; exact Ideal.zero_mem _
    · rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg hm.ne, if_pos rfl, zero_sub, neg_mem_iff, hmaxO,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      apply hϖ.not_isUnit
      refine isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hϖ0 ?_⟩
      rw [mul_one, ← mul_assoc, ← pow_two]; exact hc.symm
  have hirr : Irreducible f := hE.irreducible (maximalIdeal.isMaximal O).isPrime hmon.isPrimitive (by omega)
  have : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite O (AdjoinRoot f) := (AdjoinRoot.powerBasis' hmon).finite
  set T := AdjoinRoot.root f with hT
  have hTm : algebraMap O (AdjoinRoot f) ϖ = T ^ m := by
    have := AdjoinRoot.eval₂_root f
    rw [hf, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    rw [AdjoinRoot.algebraMap_eq]; exact this.symm
  have hcomap : ∀ M : Ideal (AdjoinRoot f), M.IsMaximal → M.comap (algebraMap O (AdjoinRoot f)) = maximalIdeal O :=
    fun M hM => eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hTM : ∀ M : Ideal (AdjoinRoot f), M.IsMaximal → T ∈ M := by
    intro M hM
    have h1 : ϖ ∈ M.comap (algebraMap O (AdjoinRoot f)) := by
      rw [hcomap M hM, hmaxO]; exact Ideal.mem_span_singleton_self ϖ
    rw [Ideal.mem_comap, hTm] at h1
    exact hM.isPrime.mem_of_pow_mem m h1
  have hMT : ∀ M : Ideal (AdjoinRoot f), M.IsMaximal → M = Ideal.span {T} := by
    intro M hM
    refine le_antisymm (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem M).2 (hTM M hM))
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      have hp : AdjoinRoot.mk f p = algebraMap O (AdjoinRoot f) (p.coeff 0) + T * AdjoinRoot.mk f p.divX := by
        conv_lhs => rw [← X_mul_divX_add p]
        rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq, add_comm]
      have hc : p.coeff 0 ∈ M.comap (algebraMap O (AdjoinRoot f)) := by
        rw [Ideal.mem_comap]
        have := M.sub_mem hz (M.mul_mem_right (AdjoinRoot.mk f p.divX) (hTM M hM))
        rwa [hp, add_sub_cancel_right] at this
      rw [hcomap M hM, hmaxO, Ideal.mem_span_singleton] at hc
      obtain ⟨c, hc⟩ := hc
      rw [hp, hc, map_mul, hTm, Ideal.mem_span_singleton]
      refine dvd_add (Dvd.dvd.mul_right (dvd_pow_self T hm.ne') _) (dvd_mul_right T _)
  have hloc : IsLocalRing (AdjoinRoot f) := by
    refine IsLocalRing.of_unique_max_ideal ?_
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (AdjoinRoot f)
    exact ⟨M, hM, fun N hN => (hMT N hN).trans (hMT M hM).symm⟩
  have hmaxT : maximalIdeal (AdjoinRoot f) = Ideal.span {T} := hMT _ (maximalIdeal.isMaximal _)
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne', AdjoinRoot.algebraMap_eq] at hTm
    refine hϖ0 (AdjoinRoot.of.injective_of_degree_ne_zero ?_ (hTm.trans (map_zero _).symm))
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hm.ne'
  have hnf : ¬IsField (AdjoinRoot f) := by
    intro hF
    rw [isField_iff_maximalIdeal_eq.mp hF] at hmaxT
    exact hT0 ((Ideal.span_singleton_eq_bot).mp hmaxT.symm)
  have hdvr : IsDiscreteValuationRing (AdjoinRoot f) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot f) hnf).out 1 5).mpr
      (show (maximalIdeal (AdjoinRoot f)).IsPrincipal from ⟨⟨T, hmaxT⟩⟩)
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, hdvr, inferInstance, T,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer T).mpr hmaxT, hTm, inferInstance⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
