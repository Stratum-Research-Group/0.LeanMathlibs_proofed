import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

open MvPowerSeries

variable {A : Type u} [CommRing A]

lemma prod_pow_mem_pow_degree {t : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I) (x : Fin t →₀ ℕ) :
    (∏ i ∈ x.support, a i ^ x i) ∈ I ^ x.degree := by
  have hd : x.degree = ∑ i ∈ x.support, x i := rfl
  rw [hd, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (ha i) _

lemma mvPolynomial_eval_mem_pow_of_coeff_eq_zero {t k : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I)
    (P : MvPolynomial (Fin t) A) (hP : ∀ x : Fin t →₀ ℕ, x.degree < k → P.coeff x = 0) :
    MvPolynomial.eval a P ∈ I ^ k := by
  rw [MvPolynomial.eval_eq]
  refine Ideal.sum_mem _ fun x _ => ?_
  by_cases hx : x.degree < k
  · simp [hP x hx]
  · exact Ideal.mul_mem_left _ _
      (Ideal.pow_le_pow_right (not_lt.mp hx) (prod_pow_mem_pow_degree I a ha x))

noncomputable def truncEvalQuotientPow {t : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I) (k : ℕ) :
    MvPowerSeries (Fin t) A →+* A ⧸ I ^ k where
  toFun F := Ideal.Quotient.mk (I ^ k) (MvPolynomial.eval a (truncTotal k F))
  map_one' := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : Subsingleton (A ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
      exact Subsingleton.elim _ _
    · rw [truncTotal_one hk.ne']; simp
  map_mul' F G := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    refine mvPolynomial_eval_mem_pow_of_coeff_eq_zero I a ha _ fun x hx => ?_
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, coeff_truncTotal_mul_truncTotal_eq_coeff_mul _ _ hx,
      sub_self]
  map_zero' := by simp
  map_add' F G := by simp

lemma truncEvalQuotientPow_apply {t : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I) (k : ℕ)
    (F : MvPowerSeries (Fin t) A) :
    truncEvalQuotientPow I a ha k F = Ideal.Quotient.mk (I ^ k) (MvPolynomial.eval a (truncTotal k F)) := rfl

lemma factorPow_comp_truncEvalQuotientPow {t : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp (truncEvalQuotientPow I a ha n) = truncEvalQuotientPow I a ha m := by
  refine RingHom.ext fun F => ?_
  rw [RingHom.comp_apply, truncEvalQuotientPow_apply, truncEvalQuotientPow_apply, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
  refine mvPolynomial_eval_mem_pow_of_coeff_eq_zero I a ha _ fun x hx => ?_
  rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, coeff_truncTotal _ (lt_of_lt_of_le hx hle), sub_self]

lemma truncEvalQuotientPow_coe {t : ℕ} (I : Ideal A) (a : Fin t → A) (ha : ∀ i, a i ∈ I) (k : ℕ)
    (p : MvPolynomial (Fin t) A) :
    truncEvalQuotientPow I a ha k (p : MvPowerSeries (Fin t) A) = Ideal.Quotient.mk (I ^ k) (MvPolynomial.eval a p) := by
  rw [truncEvalQuotientPow_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
  refine mvPolynomial_eval_mem_pow_of_coeff_eq_zero I a ha _ fun x hx => ?_
  rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, MvPolynomial.coeff_coe, sub_self]

theorem isNoetherianRing_adicCompletion_maximalIdeal (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) := by
  obtain ⟨t, a, ha⟩ := (Submodule.fg_iff_exists_fin_generating_family).mp
    (IsNoetherian.noetherian (maximalIdeal A))
  have hmem : ∀ i, a i ∈ maximalIdeal A := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hPre : IsPrecomplete (Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t) A)))
      (MvPowerSeries (Fin t) A) := inferInstance
  set I := maximalIdeal A with hI
  set J : Ideal (MvPowerSeries (Fin t) A) := Ideal.span (Set.range MvPowerSeries.X) with hJ
  let ψ : MvPowerSeries (Fin t) A →+* AdicCompletion I A :=
    AdicCompletion.liftRingHom I (truncEvalQuotientPow I a hmem) (fun hle => factorPow_comp_truncEvalQuotientPow I a hmem hle)
  have hψ : ∀ p : MvPolynomial (Fin t) A, ψ p = algebraMap A _ (MvPolynomial.eval a p) := by
    intro p
    refine AdicCompletion.ext_evalₐ (fun n => ?_)
    rw [AdicCompletion.evalₐ_liftRingHom, truncEvalQuotientPow_coe]
    simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  have hmap : J.map ψ = I.map (algebraMap A (AdicCompletion I A)) := by
    have hI' : Ideal.map (algebraMap A (AdicCompletion I A)) I =
        Ideal.span ((algebraMap A (AdicCompletion I A)) '' Set.range a) := by
      rw [← Ideal.map_span]; congr 1; exact ha.symm
    rw [hI', hJ, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext i
    simp only [Function.comp_apply]
    rw [← MvPolynomial.coe_X, hψ, MvPolynomial.eval_X]
  let : Algebra (MvPowerSeries (Fin t) A) (AdicCompletion I A) := ψ.toAlgebra
  have hsmul : ∀ n, ((J ^ n • ⊤ : Submodule (MvPowerSeries (Fin t) A) (AdicCompletion I A)) :
      Set (AdicCompletion I A)) = ((I ^ n • ⊤ : Submodule A (AdicCompletion I A)) : Set _) := by
    intro n
    rw [Ideal.smul_top_eq_map, Ideal.smul_top_eq_map, Submodule.coe_restrictScalars,
      Submodule.coe_restrictScalars, Ideal.map_pow, Ideal.map_pow, RingHom.algebraMap_toAlgebra, hmap]
  have hHaus : IsHausdorff I (AdicCompletion I A) :=
    (AdicCompletion.isAdicComplete (I := I) (M := A) hfg).toIsHausdorff
  have : IsHausdorff J (AdicCompletion I A) := ⟨fun x hx => hHaus.haus x fun n => by
    have := hx n
    rw [SModEq.zero] at this ⊢
    rw [← SetLike.mem_coe, ← hsmul n]
    exact this⟩
  have hC : ∀ c : A, ψ (MvPowerSeries.C c) = algebraMap A _ c := by
    intro c
    rw [← MvPolynomial.coe_C, hψ, MvPolynomial.eval_C]
  have hsurjQ : Function.Surjective ((J • ⊤ : Submodule _ (AdicCompletion I A)).mkQ ∘ₗ
      Algebra.linearMap (MvPowerSeries (Fin t) A) (AdicCompletion I A)) := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
    refine ⟨MvPowerSeries.C c, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, Submodule.mkQ_apply]
    rw [RingHom.algebraMap_toAlgebra, hC, Submodule.Quotient.eq]
    have hmemk : algebraMap A _ c - y ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
      rw [RingHom.mem_ker]
      simp [hc]
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ hfg] at hmemk
    have h1 := hsmul 1
    rw [pow_one, pow_one] at h1
    rw [← SetLike.mem_coe, h1, SetLike.mem_coe, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    exact hmemk
  have hsurj : Function.Surjective ψ := by
    have := surjective_of_mkQ_comp_surjective (I := J) (M := MvPowerSeries (Fin t) A)
      (N := AdicCompletion I A) hsurjQ
    intro y
    obtain ⟨x, hx⟩ := this y
    exact ⟨x, by simpa [RingHom.algebraMap_toAlgebra] using hx⟩
  exact isNoetherianRing_of_surjective _ _ ψ hsurj

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem completionIsNoetherianComplete : CompletionIsNoetherianComplete.{u} := by
  intro A _ _ _
  exact ⟨RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal A, inferInstance,
    ⟨(RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A)).symm⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
