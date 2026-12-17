import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.LocalCompletionEquiv
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.CompletionTensorProduct

variable {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing R] [Algebra A R] (P : Ideal A) [P.IsPrime]

theorem pow_le_comap_maximalIdeal_pow (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) :
    P ^ n ≤ (maximalIdeal R ^ n).comap (algebraMap A R) := by
  subst hP
  exact Ideal.le_comap_pow _ n

theorem isUnit_algebraMap_primeCompl (hP : (maximalIdeal R).comap (algebraMap A R) = P) (y : P.primeCompl) :
    IsUnit (algebraMap A R y) := by
  by_contra h
  have h2 : (y : A) ∈ (maximalIdeal R).comap (algebraMap A R) := (mem_maximalIdeal _).mpr h
  rw [hP] at h2
  exact y.2 h2

noncomputable def localizationAtPrimeToLocal (hP : (maximalIdeal R).comap (algebraMap A R) = P) : Localization.AtPrime P →+* R :=
  IsLocalization.lift (M := P.primeCompl) (isUnit_algebraMap_primeCompl P hP)

theorem localizationAtPrimeToLocal_comp_algebraMap (hP : (maximalIdeal R).comap (algebraMap A R) = P) :
    (localizationAtPrimeToLocal P hP).comp (algebraMap A (Localization.AtPrime P)) = algebraMap A R :=
  IsLocalization.lift_comp _

theorem maximalIdeal_localization_pow_eq_map (n : ℕ) : maximalIdeal (Localization.AtPrime P) ^ n =
    (P ^ n).map (algebraMap A (Localization.AtPrime P)) := by
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]

theorem maximalIdeal_pow_le_comap_localizationAtPrimeToLocal (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) :
    maximalIdeal (Localization.AtPrime P) ^ n ≤ (maximalIdeal R ^ n).comap (localizationAtPrimeToLocal P hP) := by
  rw [maximalIdeal_localization_pow_eq_map, Ideal.map_le_iff_le_comap, Ideal.comap_comap, localizationAtPrimeToLocal_comp_algebraMap]
  exact pow_le_comap_maximalIdeal_pow P hP n

theorem localCompletion_algebraMap_comp : (algebraMap (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp
    (algebraMap A (Localization.AtPrime P)) = algebraMap A (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) :=
  RingHom.ext fun _ => rfl

theorem exists_localization_sub_mem_map_pow [IsNoetherianRing A] (n : ℕ) (x : CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) :
    ∃ u : Localization.AtPrime P, x - algebraMap _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) u ∈
      (P ^ n).map (algebraMap A (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))) := by
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hfg : (maximalIdeal (Localization.AtPrime P)).FG := IsNoetherian.noetherian _
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime P)) n x)
  refine ⟨u, ?_⟩
  set y := x - algebraMap _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) u with hy
  have hz : AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime P)) n y = 0 := by
    rw [hy, map_sub, AlgHom.commutes, ← hu, Ideal.Quotient.algebraMap_eq, sub_self]
  have h0 : AdicCompletion.eval (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P) n y = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval _ y (by simp), hz, map_zero]
  have hk : y ∈ maximalIdeal (Localization.AtPrime P) ^ n •
      (⊤ : Submodule (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg]
    exact h0
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, maximalIdeal_localization_pow_eq_map, Ideal.map_map, localCompletion_algebraMap_comp] at hk
  exact hk

theorem includeRight_algebraMap_eq (hP : (maximalIdeal R).comap (algebraMap A R) = P) (u : Localization.AtPrime P) :
    Algebra.TensorProduct.includeRight (R := A) (A := R)
        (algebraMap (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) u) =
      algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (localizationAtPrimeToLocal P hP u) := by
  have := IsLocalization.ringHom_ext P.primeCompl
    (j := (Algebra.TensorProduct.includeRight (R := A) (A := R)
      (B := CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).toRingHom.comp (algebraMap _ _))
    (k := (algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp (localizationAtPrimeToLocal P hP)) (by
      refine RingHom.ext fun a => ?_
      show Algebra.TensorProduct.includeRight (R := A) (A := R)
          (algebraMap A (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) a) =
        algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (localizationAtPrimeToLocal P hP (algebraMap A _ a))
      rw [AlgHom.commutes, localizationAtPrimeToLocal, IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply])
  exact RingHom.congr_fun this u

theorem includeRight_mem_maximalIdealPowMap (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ)
    (y : CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))
    (hy : y ∈ (P ^ n).map (algebraMap A (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)))) :
    Algebra.TensorProduct.includeRight (R := A) (A := R) y ∈
      LocalCompletionIdentification.maximalIdealPowMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) n := by
  have h1 := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight (R := A) (A := R)
    (B := CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).toRingHom hy
  have hc : (Algebra.TensorProduct.includeRight (R := A) (A := R)
      (B := CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).toRingHom.comp (algebraMap A _) =
      (algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp (algebraMap A R) := by
    refine RingHom.ext fun a => ?_
    show Algebra.TensorProduct.includeRight (R := A) (A := R)
        (algebraMap A (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) a) =
      algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (algebraMap A R a)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  rw [Ideal.map_map, hc, ← Ideal.map_map] at h1
  refine Ideal.map_mono ?_ h1
  rw [Ideal.map_le_iff_le_comap]
  exact pow_le_comap_maximalIdeal_pow P hP n

theorem exists_sub_algebraMap_mem_maximalIdealPowMap [IsNoetherianRing A] (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ)
    (t : R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) :
    ∃ r : R, t - algebraMap R _ r ∈ LocalCompletionIdentification.maximalIdealPowMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) n := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
    obtain ⟨u, hu⟩ := exists_localization_sub_mem_map_pow P n x
    refine ⟨a * localizationAtPrimeToLocal P hP u, ?_⟩
    have e : a ⊗ₜ[A] x - algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (a * localizationAtPrimeToLocal P hP u) =
        algebraMap R _ a * Algebra.TensorProduct.includeRight (R := A) (A := R)
          (x - algebraMap _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) u) := by
      rw [map_sub, includeRight_algebraMap_eq P hP, map_mul, mul_sub]
      congr 1
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (includeRight_mem_maximalIdealPowMap P hP n _ hu)
  | add t1 t2 h1 h2 =>
    obtain ⟨r1, h1⟩ := h1
    obtain ⟨r2, h2⟩ := h2
    refine ⟨r1 + r2, ?_⟩
    have e : t1 + t2 - algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (r1 + r2) =
        (t1 - algebraMap R _ r1) + (t2 - algebraMap R _ r2) := by
      rw [map_add]; ring
    rw [e]
    exact add_mem h1 h2

noncomputable def completionToQuotientPow (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) :
    CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P) →ₐ[A] R ⧸ maximalIdeal R ^ n :=
  { toRingHom := (Ideal.quotientMap (maximalIdeal R ^ n) (localizationAtPrimeToLocal P hP) (maximalIdeal_pow_le_comap_localizationAtPrimeToLocal P hP n)).comp
      (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime P)) n).toRingHom
    commutes' := fun a => by
      show Ideal.quotientMap (maximalIdeal R ^ n) (localizationAtPrimeToLocal P hP) (maximalIdeal_pow_le_comap_localizationAtPrimeToLocal P hP n)
        (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime P)) n
          (AdicCompletion.of (maximalIdeal (Localization.AtPrime P)) _
            (algebraMap A (Localization.AtPrime P) a))) = _
      rw [AdicCompletion.evalₐ_of, Ideal.quotientMap_mk, localizationAtPrimeToLocal, IsLocalization.lift_eq]
      rfl }

noncomputable def tensorCompletionToQuotientPow (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) :
    R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P) →ₐ[A] R ⧸ maximalIdeal R ^ n :=
  Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ A _) (completionToQuotientPow P hP n) (fun _ _ => Commute.all _ _)

theorem tensorCompletionToQuotientPow_algebraMap (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) (r : R) :
    tensorCompletionToQuotientPow P hP n (algebraMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) r) = Ideal.Quotient.mk _ r := by
  rw [Algebra.TensorProduct.algebraMap_apply, tensorCompletionToQuotientPow, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

theorem mem_maximalIdeal_pow_of_algebraMap_mem_maximalIdealPowMap (hP : (maximalIdeal R).comap (algebraMap A R) = P) (n : ℕ) (r : R)
    (h : algebraMap R _ r ∈ LocalCompletionIdentification.maximalIdealPowMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) n) :
    r ∈ maximalIdeal R ^ n := by
  have hle : LocalCompletionIdentification.maximalIdealPowMap R (R ⊗[A] CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) n ≤
      RingHom.ker (tensorCompletionToQuotientPow P hP n).toRingHom := by
    rw [LocalCompletionIdentification.maximalIdealPowMap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show tensorCompletionToQuotientPow P hP n (algebraMap R _ x) = 0
    rw [tensorCompletionToQuotientPow_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have h3 := hle h
  rw [RingHom.mem_ker] at h3
  change tensorCompletionToQuotientPow P hP n (algebraMap R _ r) = 0 at h3
  rwa [tensorCompletionToQuotientPow_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.CompletionTensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

theorem completionEquivCompletionTensorLocalization : CompletionEquivCompletionTensorLocalization.{u} := by
  intro A R _ _ _ _ _ _ P _ hP
  exact LocalCompletionIdentification.exists_ringEquiv_localCompletion (fun n t => CompletionTensorProduct.exists_sub_algebraMap_mem_maximalIdealPowMap P hP n t) (fun n r h => CompletionTensorProduct.mem_maximalIdeal_pow_of_algebraMap_mem_maximalIdealPowMap P hP n r h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
