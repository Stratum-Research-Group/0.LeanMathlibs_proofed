import Mathlib
import LargeCharacteristic.StatementMixed
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Excellent.GRingStable
import LargeCharacteristic.Stage.RegularLocalCriteria
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Mixed.RegularGeneralisation

noncomputable section

universe u

open IsLocalRing AlgebraicGeometry Topology

namespace LargeCharacteristic.Mixed

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem excellentInt_ulift_facts :
    IsDomain (ULift.{u} ℤ) ∧ IsNoetherianRing (ULift.{u} ℤ) ∧ IsRegularRing (ULift.{u} ℤ) := by
  let eZ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  exact ⟨Function.Injective.isDomain (eZ : ULift.{u} ℤ →+* ℤ) eZ.injective,
    isNoetherianRing_of_ringEquiv ℤ eZ.symm, IsRegularRing.of_ringEquiv eZ.symm⟩

private instance excellentInt_ulift_isDomain : IsDomain (ULift.{u} ℤ) := excellentInt_ulift_facts.1

private instance excellentInt_ulift_isNoetherianRing : IsNoetherianRing (ULift.{u} ℤ) :=
  excellentInt_ulift_facts.2.1

private instance excellentInt_ulift_isRegularRing : IsRegularRing (ULift.{u} ℤ) :=
  excellentInt_ulift_facts.2.2

private theorem excellentInt_exists_surjective (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) (ULift.{u} ℤ) →+* B), Function.Surjective f := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType ℤ B)
  refine ⟨n, (f : MvPolynomial (Fin n) ℤ →+* B).comp
    (MvPolynomial.map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom), ?_⟩
  exact hf.comp (MvPolynomial.map_surjective _ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).surjective)

private theorem excellentInt_natCast_mem_of_residue {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Q.IsPrime] (k : ℕ)
    (hk : (k : ResidueField (Localization.AtPrime Q)) = 0) :
    (k : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Q := by
  have h1 : residue (Localization.AtPrime Q)
      (algebraMap (MvPolynomial (Fin n) (ULift.{u} ℤ)) (Localization.AtPrime Q) k) = 0 := by
    rw [map_natCast, map_natCast]; exact hk
  rw [residue_eq_zero_iff] at h1
  rw [← Localization.AtPrime.under_maximalIdeal (I := Q)]
  exact h1

private theorem excellentInt_isRegularRing_of_finite_unramified (F T : Type*) [Field F] [CommRing T]
    [Algebra F T] [Module.Finite F T] [Algebra.FormallyUnramified F T] : IsRegularRing T := by
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field F T
  have : IsArtinianRing T := IsArtinianRing.of_finite F T
  rw [isRegularRing_iff]
  intro p _
  have hf : IsField (Localization.AtPrime p) :=
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  let _ : Field (Localization.AtPrime p) := hf.toField
  infer_instance

private theorem excellentInt_field_completion_equiv (K : Type*) [Field K] :
    Nonempty (AdicCompletion (maximalIdeal K) K ≃ₐ[K] K) := by
  have h : maximalIdeal K = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have : IsAdicComplete (maximalIdeal K) K := h ▸ inferInstance
  exact ⟨(AdicCompletion.ofAlgEquiv (maximalIdeal K)).symm⟩

private theorem excellentInt_condition_maximal (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (L : Type u) [Field L] [Algebra O L] [Algebra (maximalIdeal O).ResidueField L]
    [IsScalarTower O (maximalIdeal O).ResidueField L] :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  have hf : Function.Surjective (algebraMap O (maximalIdeal O).ResidueField) := by
    intro y
    obtain ⟨z, hz⟩ := (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal O)).2 y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨a, by rw [← hz, Ideal.algebraMap_quotient_residueField_mk]⟩
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv
    (algebraMap O (maximalIdeal O).ResidueField) hf (maximalIdeal O)
    (maximalIdeal (maximalIdeal O).ResidueField) (map_maximalIdeal_of_surjective _ hf)
  have hinst : ‹Algebra O L› =
      ((algebraMap (maximalIdeal O).ResidueField L).comp
        (algebraMap O (maximalIdeal O).ResidueField)).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      exact IsScalarTower.algebraMap_apply O _ L r
  obtain ⟨c⟩ := excellentInt_field_completion_equiv (maximalIdeal O).ResidueField
  have hT : IsRegularRing (TensorProduct (maximalIdeal O).ResidueField
      (AdicCompletion (maximalIdeal (maximalIdeal O).ResidueField) (maximalIdeal O).ResidueField)
        L) :=
    IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.congr c AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid _ L)).symm.toRingEquiv
  subst hinst
  obtain ⟨e⟩ := Excellent.gRingStable_tensor_ringEquiv _ hf E hE L
  exact IsRegularRing.of_ringEquiv e.symm

private theorem excellentInt_isField_tensor (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    IsField (TensorProduct O (⊥ : Ideal O).ResidueField (AdicCompletion (maximalIdeal O) O)) := by
  classical
  let Oc := AdicCompletion (maximalIdeal O) O
  let F := TensorProduct O (⊥ : Ideal O).ResidueField Oc
  have := Excellent.completionFacts_isNoetherianRing O
  have : IsRegularLocalRing Oc := (Excellent.completionFacts_isRegularLocalRing_iff O).2 inferInstance
  have : IsDomain Oc := IsRegularLocalRing.isDomain Oc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmO : maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hm : maximalIdeal Oc = Ideal.span {algebraMap O Oc ϖ} := by
    have h1 : Ideal.span {algebraMap O Oc ϖ} = (Ideal.span {ϖ}).map (algebraMap O Oc) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h1, ← hmO]
    exact AdicCompletion.maximalIdeal_eq_map
  have hinj : Function.Injective (algebraMap O Oc) := AdicCompletion.of_injective (maximalIdeal O) O
  have hpow : ∀ I : Ideal Oc, I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal Oc ^ n :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := Oc)).out 5 7).1
      (show (maximalIdeal Oc).IsPrincipal from ⟨⟨_, hm⟩⟩)
  let _ := Algebra.TensorProduct.rightAlgebra (R := O) (A := (⊥ : Ideal O).ResidueField) (B := Oc)
  let M : Submonoid Oc := Algebra.algebraMapSubmonoid Oc (nonZeroDivisors O)
  have hloc : IsLocalization M F :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors O) (A := (⊥ : Ideal O).ResidueField)
      (T := Oc) (B := F)).2 inferInstance
  have hM : M ≤ nonZeroDivisors Oc := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hinj).2
      (nonZeroDivisors.ne_zero hs))
  have hFinj : Function.Injective (algebraMap Oc F) := IsLocalization.injective F hM
  have hϖu : IsUnit (algebraMap Oc F (algebraMap O Oc ϖ)) :=
    IsLocalization.map_units F (⟨_, ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero, rfl⟩ : M)
  have hunit : ∀ z : F, z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    have ha : a ≠ 0 := by
      rintro rfl
      exact hz (IsLocalization.mk'_zero _)
    obtain ⟨n, hn⟩ := hpow (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
    rw [hm, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hn
    obtain ⟨u, hu⟩ := hn.symm
    have hau : IsUnit (algebraMap Oc F a) := by
      rw [← hu, map_mul, map_pow]
      exact (hϖu.pow n).mul (u.isUnit.map _)
    show IsUnit (IsLocalization.mk' F a s)
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact hau.mul (IsUnit.of_mul_eq_one (algebraMap Oc F s)
      (by rw [IsLocalization.mk'_spec, map_one]))
  refine ⟨⟨0, 1, fun h => zero_ne_one (hFinj (by rw [map_zero, map_one]; exact h))⟩,
    mul_comm, fun {z} hz => ?_⟩
  obtain ⟨b, hb⟩ := (hunit z hz).exists_right_inv
  exact ⟨b, hb⟩

private theorem excellentInt_condition_bot (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero (⊥ : Ideal O).ResidueField]
    (L : Type u) [Field L] [Algebra O L] [Algebra (⊥ : Ideal O).ResidueField L]
    [IsScalarTower O (⊥ : Ideal O).ResidueField L]
    [FiniteDimensional (⊥ : Ideal O).ResidueField L] :
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L) := by
  let K := (⊥ : Ideal O).ResidueField
  let Oc := AdicCompletion (maximalIdeal O) O
  let _ : Field (TensorProduct O K Oc) := (excellentInt_isField_tensor O).toField
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have h1 : IsRegularRing (TensorProduct K (TensorProduct O K Oc) L) :=
    excellentInt_isRegularRing_of_finite_unramified (TensorProduct O K Oc) _
  let e : TensorProduct O Oc L ≃+* TensorProduct K (TensorProduct O K Oc) L :=
    (Algebra.TensorProduct.comm O Oc L).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange O K K L Oc).symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm K L (TensorProduct O K Oc)).toRingEquiv)
  exact IsRegularRing.of_ringEquiv e.symm

theorem excellentInt_isGRing_ulift : IsGRing (ULift.{u} ℤ) := by
  intro x _ P _ L _ _ _ _ _
  let eZ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  have : IsDomain (ULift.{u} ℤ) := Function.Injective.isDomain (eZ : ULift.{u} ℤ →+* ℤ) eZ.injective
  by_cases hPm : P = maximalIdeal (Localization.AtPrime x)
  · subst hPm
    have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ eZ.symm
    exact excellentInt_condition_maximal _ L
  have hx : x ≠ ⊥ := by
    rintro rfl
    apply hPm
    have hm : maximalIdeal (Localization.AtPrime (⊥ : Ideal (ULift.{u} ℤ))) = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    rw [hm]
    exact le_bot_iff.1 (hm ▸ le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective (eZ.symm : ℤ →+* ULift.{u} ℤ) eZ.symm.surjective
  have : IsDiscreteValuationRing (Localization.AtPrime x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (ULift.{u} ℤ) hx _
  have hP : P = ⊥ := by
    by_contra hne
    exact hPm (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal ‹_› hne))
  subst hP
  have hinj : Function.Injective ((algebraMap (Localization.AtPrime x)
      (⊥ : Ideal (Localization.AtPrime x)).ResidueField).comp
        ((algebraMap (ULift.{u} ℤ) (Localization.AtPrime x)).comp (eZ.symm : ℤ →+* ULift.{u} ℤ))) :=
    (IsFractionRing.injective (Localization.AtPrime x) _).comp
      ((IsLocalization.injective (Localization.AtPrime x) x.primeCompl_le_nonZeroDivisors).comp
        eZ.symm.injective)
  have : CharZero (⊥ : Ideal (Localization.AtPrime x)).ResidueField := charZero_of_injective_ringHom hinj
  exact excellentInt_condition_bot _ L

theorem excellentInt_isGRing (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] :
    IsGRing B := by
  obtain ⟨n, f, hf⟩ := excellentInt_exists_surjective B
  exact Excellent.gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
    (Excellent.gRingStable_quotient _ (gRingMixed_mvPolynomial excellentInt_isGRing_ulift n))

theorem excellentInt_localization_unramified (m : ℕ)
    (Q : Ideal (MvPolynomial (Fin m) (ULift.{u} ℤ))) [Q.IsPrime] {p : ℕ} (hp : p.Prime)
    (hQ : (p : MvPolynomial (Fin m) (ULift.{u} ℤ)) ∈ Q) :
    (p : Localization.AtPrime Q) ∉ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  classical
  intro hp2
  let eZ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  have : IsDomain (ULift.{u} ℤ) := Function.Injective.isDomain (eZ : ULift.{u} ℤ →+* ℤ) eZ.injective
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ eZ.symm
  set P0 : Ideal (ULift.{u} ℤ) := Ideal.span {(p : ULift.{u} ℤ)} with hP0def
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmaxZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hP0e : P0 = (Ideal.span {(p : ℤ)}).map eZ.symm := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hP0max : P0.IsMaximal := by rw [hP0e]; exact Ideal.map_isMaximal_of_equiv _
  have : P0.IsPrime := hP0max.isPrime
  have hp0 : (p : ULift.{u} ℤ) ≠ 0 := by
    intro h
    apply hpZ
    have := congrArg eZ h
    rwa [map_natCast, map_zero] at this
  let A := Localization.AtPrime P0
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing P0.primeCompl A inferInstance

  have hmA : Ideal.span {(p : A)} = maximalIdeal A := by
    have h1 : ∀ J : Ideal (ULift.{u} ℤ), J = Ideal.span {(p : ULift.{u} ℤ)} →
        Ideal.map (algebraMap (ULift.{u} ℤ) A) J = Ideal.span {(p : A)} := by
      rintro J rfl
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← h1 P0 hP0def]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hpA : (p : A) ≠ 0 := by
    intro h
    rw [← map_natCast (algebraMap (ULift.{u} ℤ) A), IsLocalization.map_eq_zero_iff P0.primeCompl] at h
    obtain ⟨⟨s, hs⟩, hs0⟩ := h
    rcases mul_eq_zero.mp hs0 with h1 | h1
    · exact hs (by rw [show s = 0 from h1]; exact P0.zero_mem)
    · exact hp0 h1
  have hnf : ¬ IsField A := by
    intro hf
    have hbot : maximalIdeal A = ⊥ := (isField_iff_maximalIdeal_eq).mp hf
    have : (p : A) ∈ maximalIdeal A := hmA ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Ideal.mem_bot] at this
    exact hpA this
  have hdimA : ¬ ringKrullDim A ≤ 0 := fun h => by
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr h
    exact hnf Ring.KrullDimLE.isField_of_isDomain
  have hdim : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim A := by
    have h0 : (0 : WithBot ℕ∞) < ringKrullDim A := lt_of_not_ge hdimA
    first
      | exact Order.one_le_iff_pos.mpr h0
      | exact Order.succ_le_of_lt h0

  let S := MvPolynomial (Fin m) (ULift.{u} ℤ)
  let T := MvPolynomial (Fin m) A
  let N : Submonoid S := P0.primeCompl.map (MvPolynomial.C (σ := Fin m))
  have : IsLocalization N T := MvPolynomial.isLocalization P0.primeCompl A
  have hdisj : Disjoint (N : Set S) (Q : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ hcQ
    have hsup : P0 ⊔ Ideal.span {c} = ⊤ := by
      refine hP0max.1.2 _ (lt_of_le_of_ne le_sup_left fun h => hc ?_)
      rw [h]; exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    have h1 : (1 : ULift.{u} ℤ) ∈ P0 ⊔ Ideal.span {c} := hsup ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    apply (inferInstance : Q.IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have := congrArg (MvPolynomial.C (σ := Fin m)) hxy
    rw [map_add, map_mul, map_mul, map_one, map_natCast] at this
    rw [← this]
    exact Q.add_mem (Q.mul_mem_left _ hQ) (Q.mul_mem_left _ hcQ)
  let Q' : Ideal T := Q.map (algebraMap S T)
  have hQ'p : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N T Q inferInstance hdisj
  have hQ'c : Q'.comap (algebraMap S T) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint N T (I := Q) inferInstance hdisj
  let L' := Localization.AtPrime Q'
  have : IsLocalization.AtPrime L' (Q'.comap (algebraMap S T)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := N) (T := L') Q'
  have : IsLocalization.AtPrime L' Q := by convert this; exact hQ'c.symm
  let e : Localization.AtPrime Q ≃+* L' :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) L').toRingEquiv

  have hpQ' : (p : T) ∈ Q' := by
    have := Ideal.mem_map_of_mem (algebraMap S T) hQ
    rwa [map_natCast] at this
  have hQ'C : Q'.comap (MvPolynomial.C : A →+* T) = maximalIdeal A := by
    have hle : maximalIdeal A ≤ Q'.comap (MvPolynomial.C : A →+* T) := by
      rw [← hmA, Ideal.span_le, Set.singleton_subset_iff]
      show MvPolynomial.C (p : A) ∈ Q'
      rw [map_natCast]; exact hpQ'
    exact ((maximalIdeal.isMaximal A).eq_of_le (Ideal.comap_isPrime _ Q').ne_top hle).symm
  obtain ⟨-, hind⟩ := regularLocalCriteria_localization_mvPolynomial (A := A) (a := 1)
    (fun _ => (p : A)) (by rw [Set.range_const]; exact hmA) hdim Q' hQ'C
  have hpL : (p : L') ∈ maximalIdeal L' ^ 2 := by
    have := Ideal.mem_map_of_mem (e : Localization.AtPrime Q →+* L') hp2
    have hm : Ideal.map (e : Localization.AtPrime Q →+* L') (maximalIdeal _) = maximalIdeal L' :=
      map_maximalIdeal_of_surjective _ e.surjective
    rwa [Ideal.map_pow, hm, map_natCast] at this
  have := (hind (fun _ => 1) (fun _ => 0) (by simpa using hpL)).1 0
  exact (maximalIdeal.isMaximal L').ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)

private theorem excellentInt_hasHeightFormula_ringEquiv {A A' : Type*} [CommRing A] [CommRing A']
    (e : A ≃+* A') (h : HasHeightFormula A) : HasHeightFormula A' := by
  intro P hP
  have h1 := h (P.comap (e : A →+* A')) (Ideal.comap_isPrime _ _)
  have hh : (P.comap (e : A →+* A')).height = P.height := by exact RingEquiv.height_comap e P
  rw [hh] at h1
  have h2 : ringKrullDim (A ⧸ P.comap (e : A →+* A')) = ringKrullDim (A' ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e
      (Ideal.map_comap_of_surjective _ e.surjective P).symm)
  rw [← h2, h1]
  exact ringKrullDim_eq_of_ringEquiv e

private theorem excellentInt_hasHeightFormula_localization (n : ℕ)
    (Q : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Q.IsPrime] :
    HasHeightFormula (Localization.AtPrime Q) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) (ULift.{u} ℤ)) (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have hnat : ∀ k : ℕ, k ≠ 0 → (k : Localization.AtPrime Q) ≠ 0 := by
    intro k hk h
    rw [← map_natCast (algebraMap (MvPolynomial (Fin n) (ULift.{u} ℤ)) (Localization.AtPrime Q)),
      ← map_zero (algebraMap (MvPolynomial (Fin n) (ULift.{u} ℤ)) (Localization.AtPrime Q))] at h
    have h2 := hinj h
    rw [← map_natCast (MvPolynomial.C (σ := Fin n) : ULift.{u} ℤ →+* _),
      ← map_zero (MvPolynomial.C (σ := Fin n) : ULift.{u} ℤ →+* _)] at h2
    have h3 := MvPolynomial.C_injective _ _ h2
    have h4 := congrArg (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) h3
    rw [map_natCast, map_zero] at h4
    exact hk (by exact_mod_cast h4)
  apply completeCatenary_hasHeightFormula_of_completion
  by_cases hch : ∃ p : ℕ, p.Prime ∧ (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Q
  · obtain ⟨p, hp, hpQ⟩ := hch
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (ResidueField (Localization.AtPrime Q)) p := by
      rw [CharP.charP_iff_prime_eq_zero hp]
      have : algebraMap _ (Localization.AtPrime Q) (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈
          maximalIdeal (Localization.AtPrime Q) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hpQ
      rw [map_natCast, ← residue_eq_zero_iff, map_natCast] at this
      exact this
    obtain ⟨C, _, k, hC, ⟨E⟩⟩ := completeCatenary_completion_equiv_cohen (p := p)
      (Localization.AtPrime Q) (hnat p hp.ne_zero)
      (excellentInt_localization_unramified n Q hp hpQ)
    exact excellentInt_hasHeightFormula_ringEquiv E.symm
      (completeCatenary_hasHeightFormula_mvPowerSeries_cohen hC k)
  · simp only [not_exists, not_and] at hch
    have hκ : ringChar (ResidueField (Localization.AtPrime Q)) = 0 := by
      rcases CharP.char_is_prime_or_zero (ResidueField (Localization.AtPrime Q))
        (ringChar (ResidueField (Localization.AtPrime Q))) with hp | h0
      · exact absurd (excellentInt_natCast_mem_of_residue Q _ (ringChar.Nat.cast_ringChar)) (hch _ hp)
      · exact h0
    have hL : ringChar (Localization.AtPrime Q) = 0 := by
      rcases CharP.char_is_prime_or_zero (Localization.AtPrime Q)
        (ringChar (Localization.AtPrime Q)) with hp | h0
      · exact absurd ringChar.Nat.cast_ringChar (hnat _ hp.ne_zero)
      · exact h0
    obtain ⟨κ, _, k, ⟨E⟩⟩ := completeCatenary_completion_equiv_field (Localization.AtPrime Q)
      (hL.trans hκ.symm)
    exact excellentInt_hasHeightFormula_ringEquiv E.symm
      (completeCatenary_hasHeightFormula_mvPowerSeries_field κ k)

theorem excellentInt_isUniversallyCatenaryRing (B : Type u) [CommRing B]
    [Algebra.FiniteType ℤ B] : IsUniversallyCatenaryRing B := by
  intro B' _ _ _
  have : Algebra.FiniteType ℤ B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  obtain ⟨n, f, hf⟩ := excellentInt_exists_surjective B'
  exact completeCatenary_isCatenaryRing_of_surjective f hf
    (completeCatenary_isCatenaryRing_of_localization fun Q _ =>
      excellentInt_hasHeightFormula_localization n Q)

private theorem excellentInt_mem_sq_of_pderiv {R0 : Type*} [CommRing R0] {n : ℕ} (Q : Ideal (MvPolynomial (Fin n) R0))
    [Q.IsPrime] [Algebra.FormallySmooth R0 (ResidueField (Localization.AtPrime Q))]
    (a : MvPolynomial (Fin n) R0) (ha : a ∈ Q) (hd : ∀ i, MvPolynomial.pderiv i a ∈ Q) :
    algebraMap _ (Localization.AtPrime Q) a ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  classical
  have : Algebra.FormallySmooth R0 (Localization.AtPrime Q) :=
    Algebra.FormallySmooth.comp R0 (MvPolynomial (Fin n) R0) (Localization.AtPrime Q)
  have hsurj : Function.Surjective (algebraMap (Localization.AtPrime Q)
      (ResidueField (Localization.AtPrime Q))) := IsLocalRing.residue_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := R0)
    (P := Localization.AtPrime Q) (A := ResidueField (Localization.AtPrime Q)) hsurj).1
      inferInstance
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor R0
      (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) := by
    intro x y hxy
    have := congrArg l hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hl] at this
  have hmQ : ∀ c ∈ Q, algebraMap _ (Localization.AtPrime Q) c ∈ maximalIdeal (Localization.AtPrime Q) := by
    intro c hc
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hc
  have hmem : algebraMap _ (Localization.AtPrime Q) a ∈
      RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) := by
    rw [RingHom.mem_ker]
    exact (residue_eq_zero_iff _).mpr (hmQ a ha)
  have hzero : KaehlerDifferential.kerCotangentToTensor R0 (Localization.AtPrime Q)
      (ResidueField (Localization.AtPrime Q))
      ((RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q)))).toCotangent
        ⟨_, hmem⟩) = 0 := by
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    simp only
    rw [← KaehlerDifferential.map_D R0 R0 (MvPolynomial (Fin n) R0) (Localization.AtPrime Q),
      ← (KaehlerDifferential.mvPolynomialBasis R0 (Fin n)).sum_repr
        (KaehlerDifferential.D R0 (MvPolynomial (Fin n) R0) a)]
    simp only [map_sum, LinearMap.map_smul_of_tower, TensorProduct.tmul_sum,
      KaehlerDifferential.mvPolynomialBasis_repr_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← algebraMap_smul (Localization.AtPrime Q), ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    rw [show algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap _ (Localization.AtPrime Q) (MvPolynomial.pderiv i a)) = 0 from
        (residue_eq_zero_iff _).mpr (hmQ _ (hd i)), TensorProduct.zero_tmul]
  have h2 := hinj (hzero.trans (map_zero _).symm)
  rw [Ideal.toCotangent_eq_zero] at h2
  have hk : RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) =
      maximalIdeal (Localization.AtPrime Q) := ker_residue
  have h3 : algebraMap _ (Localization.AtPrime Q) a ∈
      RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) ^ 2 := h2
  rw [hk] at h3
  exact h3

private theorem excellentInt_formallySmooth_of_charZero (K : Type u) [Field K] [CharZero K] [Algebra (ULift.{u} ℤ) K]
    [Algebra.EssFiniteType (ULift.{u} ℤ) K] : Algebra.FormallySmooth (ULift.{u} ℤ) K := by
  let eZ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let : Algebra (ULift.{u} ℤ) ℤ := (eZ : ULift.{u} ℤ →+* ℤ).toAlgebra
  have hK : ∀ x : ULift.{u} ℤ, algebraMap (ULift.{u} ℤ) K x = (x.down : K) := by
    intro x
    have : (algebraMap (ULift.{u} ℤ) K).comp (eZ.symm : ℤ →+* ULift.{u} ℤ) = Int.castRingHom K :=
      RingHom.ext_int _ _
    have h2 := RingHom.congr_fun this x.down
    calc algebraMap (ULift.{u} ℤ) K x = algebraMap (ULift.{u} ℤ) K (eZ.symm x.down) := rfl
      _ = _ := h2
  have hT1 := IsScalarTower.of_algebraMap_eq (R := ULift.{u} ℤ) (S := ℤ) (A := K) fun x => by
      rw [hK, algebraMap_int_eq, eq_intCast]; rfl
  have hT2 := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ULift.{u} ℤ) (A := K) fun n => by
      rw [algebraMap_int_eq, eq_intCast, algebraMap_int_eq, eq_intCast, map_intCast]
  have : Algebra.FormallySmooth (ULift.{u} ℤ) ℤ :=
    Algebra.FormallySmooth.of_equiv
      (AlgEquiv.ofRingEquiv (f := eZ) (fun x => rfl) : ULift.{u} ℤ ≃ₐ[ULift.{u} ℤ] ℤ)
  have : Algebra.FormallyEtale ℤ ℚ := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.EssFiniteType ℤ K := by
    have : Algebra.EssFiniteType ℤ (ULift.{u} ℤ) :=
      Algebra.EssFiniteType.of_finiteType ..
    exact Algebra.EssFiniteType.comp ℤ (ULift.{u} ℤ) K
  have : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  have : Algebra.FormallySmooth ℚ K := inferInstance
  have : Algebra.FormallySmooth ℤ K := Algebra.FormallySmooth.comp ℤ ℚ K
  exact Algebra.FormallySmooth.comp (ULift.{u} ℤ) ℤ K

private theorem excellentInt_exists_minor {K : Type*} [Field K] {n h : ℕ} (M : Matrix (Fin n) (Fin h) K)
    (hM : LinearIndependent K fun j i => M i j) :
    ∃ ρ : Fin h → Fin n, (M.submatrix ρ id).det ≠ 0 := by
  classical
  have htop : Submodule.span K (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hc : (fun j => f (Pi.single j 1)) = 0 := by
      refine funext (Fintype.linearIndependent_iff.mp hM _ ?_)
      ext i
      have h1 : f (M i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
      have h2 : M i = ∑ j, M i j • (Pi.single j 1 : Fin h → K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [h2, map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    refine LinearMap.pi_ext fun j x => ?_
    have := congrFun hc j
    simp only [Pi.zero_apply] at this
    rw [show (Pi.single j x : Fin h → K) = x • Pi.single j 1 by
      ext k; by_cases hk : k = j <;> simp [hk], map_smul, this, smul_zero]
    rfl
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range M)
  rw [htop] at hbspan
  have : Finite b := hbli.setFinite.to_subtype
  let B : Module.Basis b K (Fin h → K) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  have hfin : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = h := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  let ev : Fin h ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hsel : ∀ v : b, ∃ i, M i = v := fun v => hbsub v.2
  choose sel hsel using hsel
  refine ⟨fun k => sel (ev k), ?_⟩
  have hrows : LinearIndependent K fun k => (M.submatrix (fun k => sel (ev k)) id) k := by
    have : (fun k => (M.submatrix (fun k => sel (ev k)) id) k) = fun k => (ev k : Fin h → K) := by
      ext k i
      simp [Matrix.submatrix_apply, hsel]
    rw [this]
    exact hbli.comp ev ev.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)
    |>.ne_zero

private theorem excellentInt_exists_jacobian_minor {R0 : Type*} [CommRing R0] {n h : ℕ} (Q : Ideal (MvPolynomial (Fin n) R0))
    [Q.IsPrime] [Algebra.FormallySmooth R0 (ResidueField (Localization.AtPrime Q))]
    (gg : Fin h → MvPolynomial (Fin n) R0) (hgQ : ∀ j, gg j ∈ Q)
    (hind : ∀ a : Fin h → Localization.AtPrime Q,
      ∑ j, a j * algebraMap _ (Localization.AtPrime Q) (gg j) ∈
        maximalIdeal (Localization.AtPrime Q) ^ 2 → ∀ j, a j ∈ maximalIdeal (Localization.AtPrime Q)) :
    ∃ ρ : Fin h → Fin n, (Matrix.of fun i j => MvPolynomial.pderiv (ρ i) (gg j)).det ∉ Q := by
  classical
  let κS : (MvPolynomial (Fin n) R0) →+* ResidueField (Localization.AtPrime Q) := (residue (Localization.AtPrime Q)).comp (algebraMap (MvPolynomial (Fin n) R0) (Localization.AtPrime Q))
  have hκ : ∀ c : (MvPolynomial (Fin n) R0), κS c = 0 ↔ c ∈ Q := by
    intro c
    show residue (Localization.AtPrime Q) (algebraMap (MvPolynomial (Fin n) R0) (Localization.AtPrime Q) c) = 0 ↔ _
    have hU := Localization.AtPrime.under_maximalIdeal (I := Q)
    rw [residue_eq_zero_iff]
    constructor
    · intro h; rw [← hU]; exact h
    · intro h; rw [← hU] at h; exact h
  let Mb : Matrix (Fin n) (Fin h) (ResidueField (Localization.AtPrime Q)) := fun i j => κS (MvPolynomial.pderiv i (gg j))
  have hMli : LinearIndependent (ResidueField (Localization.AtPrime Q)) fun j i => Mb i j := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose x hx using fun j => residue_surjective (R := Localization.AtPrime Q) (c j)
    obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ x
    choose a ha using fun j => hint j (Finset.mem_univ j)
    have hsP : κS s ≠ 0 := fun h0 => hs ((hκ s).mp h0)
    have hres : ∀ j, κS (a j) = κS s * c j := by
      intro j
      show residue (Localization.AtPrime Q) (algebraMap (MvPolynomial (Fin n) R0) (Localization.AtPrime Q) (a j)) = residue (Localization.AtPrime Q) (algebraMap (MvPolynomial (Fin n) R0) (Localization.AtPrime Q) s) * c j
      rw [ha j, Algebra.smul_def, map_mul, hx j]
    have hrow : ∀ i, ∑ j, a j * MvPolynomial.pderiv i (gg j) ∈ Q := by
      intro i
      rw [← hκ, map_sum]
      simp_rw [map_mul, hres, mul_assoc, ← Finset.mul_sum]
      have h2 : ∑ j, c j * κS (MvPolynomial.pderiv i (gg j)) = 0 := by
        simpa [Mb, Finset.sum_apply] using congrFun hc i
      rw [h2, mul_zero]
    have hFQ : ∑ j, a j * gg j ∈ Q := Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgQ j)
    have hFd : ∀ i, MvPolynomial.pderiv i (∑ j, a j * gg j) ∈ Q := by
      intro i
      simp only [map_sum, Derivation.leibniz, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      exact Ideal.add_mem _ (hrow i) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgQ j))
    have hF2 := excellentInt_mem_sq_of_pderiv Q _ hFQ hFd
    rw [map_sum] at hF2
    simp_rw [map_mul] at hF2
    have hmem := hind _ hF2
    intro j
    have h0 : κS (a j) = 0 := (residue_eq_zero_iff _).mpr (hmem j)
    rw [hres j] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsP
  obtain ⟨ρ, hρ⟩ := excellentInt_exists_minor Mb hMli
  refine ⟨ρ, fun hdet => hρ ?_⟩
  have h3 := (hκ _).mpr hdet
  rw [RingHom.map_det] at h3
  convert h3 using 2
  ext i j; rfl

private theorem excellentInt_toCotangent_sum {R : Type*} [CommRing R] [IsLocalRing R] {h : ℕ}
    (a : Fin h → R) (x : Fin h → R) (hx : ∀ j, x j ∈ maximalIdeal R)
    (hs : ∑ j, a j * x j ∈ maximalIdeal R) :
    (maximalIdeal R).toCotangent ⟨_, hs⟩ =
      ∑ j, residue R (a j) • (maximalIdeal R).toCotangent ⟨x j, hx j⟩ := by
  have : (⟨_, hs⟩ : maximalIdeal R) = ∑ j, a j • (⟨x j, hx j⟩ : maximalIdeal R) := by
    ext1
    simp [smul_eq_mul]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  exact (algebraMap_smul (ResidueField R) (a j) _).symm

private theorem excellentInt_exists_independent_generators {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] [IsRegularLocalRing R]
    (I : Ideal S) (hIm : I.map (algebraMap S R) ≤ maximalIdeal R)
    (hreg : IsRegularLocalRing (R ⧸ I.map (algebraMap S R))) :
    ∃ (h : ℕ) (g : Fin h → S), (∀ j, g j ∈ I) ∧
      (∀ a : Fin h → R, ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R ^ 2 →
        ∀ j, a j ∈ maximalIdeal R) ∧
      I.map (algebraMap S R) = Ideal.span (Set.range fun j => algebraMap S R (g j)) := by
  classical
  have hmem : ∀ i : I, algebraMap S R i ∈ maximalIdeal R :=
    fun i => hIm (Ideal.mem_map_of_mem _ i.2)
  let φ : I → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨_, hmem i⟩
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (ResidueField R) (Set.range φ)
  have hbfin : b.Finite := hbli.setFinite
  have hsel : ∀ v : b, ∃ i : I, φ i = v := fun v => hbsub v.2
  choose sel hsel using hsel
  let ev : Fin hbfin.toFinset.card ≃ b :=
    hbfin.toFinset.equivFin.symm.trans (Equiv.subtypeEquivRight fun v => hbfin.mem_toFinset)
  let g : Fin hbfin.toFinset.card → S := fun j => (sel (ev j) : S)
  have hgI : ∀ j, g j ∈ I := fun j => (sel (ev j)).2
  have hgm : ∀ j, algebraMap S R (g j) ∈ maximalIdeal R := fun j => hmem (sel (ev j))
  have hφg : ∀ j, (maximalIdeal R).toCotangent ⟨_, hgm j⟩ = (ev j : CotangentSpace R) :=
    fun j => hsel (ev j)
  have hli : LinearIndependent (ResidueField R) fun j => (ev j : CotangentSpace R) :=
    hbli.comp ev ev.injective

  have hind : ∀ a : Fin hbfin.toFinset.card → R,
      ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R ^ 2 → ∀ j, a j ∈ maximalIdeal R := by
    intro a ha j
    have hs : ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R :=
      Ideal.pow_le_self two_ne_zero ha
    have h0 := excellentInt_toCotangent_sum a _ hgm hs
    rw [(Ideal.toCotangent_eq_zero _ _).mpr (by rw [pow_two] at ha ⊢; exact ha)] at h0
    simp_rw [hφg] at h0
    have := Fintype.linearIndependent_iff.mp hli (fun j => residue R (a j)) h0.symm j
    exact (residue_eq_zero_iff _).mp this
  set J := I.map (algebraMap S R) with hJ
  set G := Ideal.span (Set.range fun j => algebraMap S R (g j)) with hG
  have hGJ : G ≤ J :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => Ideal.mem_map_of_mem _ (hgI j))

  have hspanW : ∀ x (hx : x ∈ J), (maximalIdeal R).toCotangent ⟨x, hIm hx⟩ ∈
      Submodule.span (ResidueField R) (Set.range φ) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    | zero =>
      rw [show (⟨0, _⟩ : maximalIdeal R) = 0 from rfl, map_zero]
      exact Submodule.zero_mem _
    | add y z hy hz ihy ihz =>
      rw [show (⟨y + z, _⟩ : maximalIdeal R) = ⟨y, hIm hy⟩ + ⟨z, hIm hz⟩ from rfl, map_add]
      exact Submodule.add_mem _ ihy ihz
    | smul r y hy ihy =>
      rw [show (⟨r • y, _⟩ : maximalIdeal R) = r • ⟨y, hIm hy⟩ from rfl, map_smul,
        ← algebraMap_smul (ResidueField R)]
      exact Submodule.smul_mem _ _ ihy
  have hbrange : b = Set.range fun j => (ev j : CotangentSpace R) := by
    ext v
    refine ⟨fun hv => ⟨ev.symm ⟨v, hv⟩, by simp⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact (ev j).2
  have hJmod : ∀ x ∈ J, ∃ a : Fin hbfin.toFinset.card → R,
      x - ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R ^ 2 := by
    intro x hx
    have h1 := hspanW x hx
    rw [← hbspan, hbrange, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    choose a ha using fun j => residue_surjective (R := R) (c j)
    refine ⟨a, ?_⟩
    have hs : ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgm j)
    have hsub : x - ∑ j, a j * algebraMap S R (g j) ∈ maximalIdeal R :=
      Ideal.sub_mem _ (hIm hx) hs
    refine (Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨_, hsub⟩).mp ?_
    rw [show (⟨_, hsub⟩ : maximalIdeal R) = ⟨x, hIm hx⟩ - ⟨_, hs⟩ from rfl, map_sub,
      excellentInt_toCotangent_sum a _ hgm hs]
    simp_rw [hφg, ha, hc, sub_self]
  refine ⟨hbfin.toFinset.card, g, hgI, hind, ?_⟩
  by_contra hne
  obtain ⟨hGreg, hGdim⟩ := regularQuotient_of_independent (fun j => algebraMap S R (g j)) hgm hind
  obtain ⟨e, ybar, hdimJ, hspanJ⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (R ⧸ J)
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := J) (ybar i)
  have hmJ : maximalIdeal (R ⧸ J) = (maximalIdeal R).map (Ideal.Quotient.mk J) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hym : ∀ i, y i ∈ maximalIdeal R := by
    intro i
    have h1 : Ideal.Quotient.mk J (y i) ∈ maximalIdeal (R ⧸ J) := by
      rw [hy i, ← hspanJ]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
    exact fun hu => h1 (hu.map _)
  set N : Ideal R := Ideal.span (Set.range y) ⊔ G with hN
  have hmN : maximalIdeal R ≤ N ⊔ maximalIdeal R • maximalIdeal R := by
    intro x hx
    have hxJ : Ideal.Quotient.mk J x ∈ maximalIdeal (R ⧸ J) := by
      rw [hmJ]; exact Ideal.mem_map_of_mem _ hx
    rw [← hspanJ, Ideal.mem_span_range_iff_exists_fun] at hxJ
    obtain ⟨cbar, hc⟩ := hxJ
    choose c hc' using fun i => Ideal.Quotient.mk_surjective (I := J) (cbar i)
    have hxy : x - ∑ i, c i * y i ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp_rw [map_mul, hc', hy, hc, sub_self]
    obtain ⟨a, ha⟩ := hJmod _ hxy
    have e1 : x = (∑ i, c i * y i + ∑ j, a j * algebraMap S R (g j)) +
        (x - ∑ i, c i * y i - ∑ j, a j * algebraMap S R (g j)) := by ring
    rw [e1]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ ?_ ?_))
      (Submodule.mem_sup_right ?_)
    · exact Submodule.mem_sup_left
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact Submodule.mem_sup_right
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
    · rw [Ideal.smul_eq_mul, ← pow_two]; exact ha
  have hmN' : maximalIdeal R ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal R).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hmN
  have hmeq : maximalIdeal R = N := le_antisymm hmN'
    (sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr hym)) (hGJ.trans hIm))
  have hNfin : N = Ideal.span (Set.range y ∪ Set.range fun j => algebraMap S R (g j)) := by
    rw [hN, hG, Ideal.span_union]
  have hd : (maximalIdeal R).spanFinrank ≤ e + hbfin.toFinset.card := by
    rw [hmeq, hNfin]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_range _).union (Set.finite_range _))).trans ?_
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
    · rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  obtain ⟨x0, hx0J, hx0G⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hGJ (Ne.symm hne))
  have : IsRegularLocalRing (R ⧸ G) := hGreg
  have : IsDomain (R ⧸ G) := IsRegularLocalRing.isDomain (R ⧸ G)
  have hxb : Ideal.Quotient.mk G x0 ∈ nonZeroDivisors (R ⧸ G) :=
    mem_nonZeroDivisors_of_ne_zero fun h => hx0G (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxb
  let ψ : (R ⧸ G) ⧸ Ideal.span {Ideal.Quotient.mk G x0} →+* R ⧸ J :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hGJ) fun w hw => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx0J, mul_zero]
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk G r), rfl⟩
  have h2 := ringKrullDim_le_of_surjective ψ hψ
  have hR := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hD := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ G)
  rw [hdimJ] at h2
  rw [← hD] at h1 hGdim
  rw [← hR, Fintype.card_fin] at hGdim
  have h3 : ((e : ℕ) : WithBot ℕ∞) + 1 ≤ ((maximalIdeal (R ⧸ G)).spanFinrank : WithBot ℕ∞) :=
    (add_le_add h2 le_rfl).trans h1
  have h4 : e + 1 ≤ (maximalIdeal (R ⧸ G)).spanFinrank := by exact_mod_cast h3
  have h5 : (maximalIdeal (R ⧸ G)).spanFinrank + hbfin.toFinset.card =
      (maximalIdeal R).spanFinrank := by exact_mod_cast hGdim
  omega

private theorem excellentInt_spread_span {S : Type*} [CommRing S] [IsNoetherianRing S]
    (I : Ideal S) (Q : Ideal S) [Q.IsPrime] {h : ℕ} (g : Fin h → S) (hgI : ∀ j, g j ∈ I)
    (hspan : I.map (algebraMap S (Localization.AtPrime Q)) =
      Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime Q) (g j))) :
    ∃ t ∉ Q, ∀ (Z : Ideal S) [Z.IsPrime], t ∉ Z →
      I.map (algebraMap S (Localization.AtPrime Z)) =
        Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime Z) (g j)) := by
  classical
  have hmapspan : ∀ (Z : Ideal S) [Z.IsPrime],
      Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime Z) (g j)) =
        (Ideal.span (Set.range g)).map (algebraMap S _) := by
    intro Z _
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian I : I.FG)
  have hF' : Ideal.span (F : Set S) = I := hF
  have hloc : ∀ f ∈ F, ∃ t ∉ Q, t * f ∈ Ideal.span (Set.range g) := by
    intro f hf
    have hfI : f ∈ I := hF' ▸ Ideal.subset_span hf
    have h1 : algebraMap S (Localization.AtPrime Q) f ∈
        (Ideal.span (Set.range g)).map (algebraMap S _) := by
      rw [← hmapspan, ← hspan]
      exact Ideal.mem_map_of_mem _ hfI
    rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl] at h1
    obtain ⟨⟨⟨x, hx⟩, ⟨m, hm⟩⟩, hxm⟩ := h1
    simp only at hxm
    rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at hxm
    obtain ⟨⟨c, hc⟩, hc'⟩ := hxm
    refine ⟨c * m, fun h1 => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h1 with h2 | h2
      exacts [hc h2, hm h2]
    · have e1 : c * m * f = c * x := by
        simp only at hc'
        rw [← hc']
        ring
      rw [e1]
      exact Ideal.mul_mem_left _ _ hx
  choose! t ht using hloc
  have hprod : ∀ (Z : Ideal S) [Z.IsPrime], ∏ f ∈ F, t f ∉ Z → ∀ f ∈ F, t f ∉ Z := by
    intro Z _ hZ f hf h1
    exact hZ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem t hf) h1)
  refine ⟨∏ f ∈ F, t f, fun h1 => ?_, fun Z _ hZ => le_antisymm ?_ ?_⟩
  · obtain ⟨f, hf, hfQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := ‹Q.IsPrime›)).mp h1
    exact (ht f hf).1 hfQ
  · rw [← hF', Ideal.map_span, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hu : IsUnit (algebraMap S (Localization.AtPrime Z) (t f)) :=
      IsLocalization.map_units _ (⟨t f, hprod Z hZ f hf⟩ : Z.primeCompl)
    rw [hmapspan]
    refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (ht f hf).2
  · rw [hmapspan]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hgI))

private theorem excellentInt_localization_quotient_equiv {S B : Type*} [CommRing S] [CommRing B]
    (ψ : S →+* B) (hψ : Function.Surjective ψ) (z : Ideal B) [z.IsPrime] :
    Nonempty (Localization.AtPrime (z.comap ψ) ⧸
      (RingHom.ker ψ).map (algebraMap S (Localization.AtPrime (z.comap ψ))) ≃+*
        Localization.AtPrime z) := by
  obtain ⟨e, -⟩ := formalFibreTransfer_equiv ψ hψ z (RingHom.ker ψ) le_rfl
  have h0 : ((RingHom.ker ψ).map ψ).map (algebraMap B (Localization.AtPrime z)) = ⊥ := by
    have h1 : (RingHom.ker ψ).map ψ = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact RingHom.mem_ker.mp hx
    rw [h1, Ideal.map_bot]
  exact ⟨e.trans ((Ideal.quotEquivOfEq h0).trans (RingEquiv.quotientBot _))⟩

private theorem excellentInt_essFiniteType_residue {R0 : Type*} [CommRing R0] {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) R0)) [Q.IsPrime] :
    Algebra.EssFiniteType R0 (ResidueField (Localization.AtPrime Q)) := by
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) R0) (Localization.AtPrime Q) :=
    Algebra.EssFiniteType.of_isLocalization _ Q.primeCompl
  have : Algebra.EssFiniteType R0 (Localization.AtPrime Q) :=
    Algebra.EssFiniteType.comp R0 (MvPolynomial (Fin n) R0) _
  have : Algebra.FiniteType (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q)) :=
    Algebra.FiniteType.of_surjective
      (Algebra.ofId (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q)))
      residue_surjective
  exact Algebra.EssFiniteType.comp R0 (Localization.AtPrime Q) _

private theorem excellentInt_charZero_residue {n : ℕ}
    (Q : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Q.IsPrime]
    (hQ : ∀ p : ℕ, p.Prime → (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∉ Q) :
    CharZero (ResidueField (Localization.AtPrime Q)) := by
  have h0 : ringChar (ResidueField (Localization.AtPrime Q)) = 0 := by
    rcases CharP.char_is_prime_or_zero (ResidueField (Localization.AtPrime Q))
      (ringChar (ResidueField (Localization.AtPrime Q))) with hp | h0
    · exact absurd (excellentInt_natCast_mem_of_residue Q _ ringChar.Nat.cast_ringChar) (hQ _ hp)
    · exact h0
  have : CharP (ResidueField (Localization.AtPrime Q)) 0 := ringChar.of_eq h0
  exact CharP.charP_to_charZero _

theorem excellentInt_regular_near_of_charZero (B : Type u) [CommRing B]
    [Algebra.FiniteType ℤ B] (q : Ideal B) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) (h0 : ringChar q.ResidueField = 0) :
    ∃ g ∉ q, ∀ (z : Ideal B) [z.IsPrime], g ∉ z → IsRegularLocalRing (Localization.AtPrime z) := by
  classical
  obtain ⟨n, ψ, hψ⟩ := excellentInt_exists_surjective B
  have : (q.comap ψ).IsPrime := Ideal.comap_isPrime ψ q
  have hQreg : IsRegularLocalRing (Localization.AtPrime (q.comap ψ) ⧸
      (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ)))) := by
    obtain ⟨e⟩ := excellentInt_localization_quotient_equiv ψ hψ q
    exact IsRegularLocalRing.of_ringEquiv e.symm
  have hkerQ : RingHom.ker ψ ≤ q.comap ψ := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact q.zero_mem
  have hIm : (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ))) ≤
      maximalIdeal (Localization.AtPrime (q.comap ψ)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hkerQ
  obtain ⟨h, g, hgI, hind, hspan⟩ :=
    excellentInt_exists_independent_generators (RingHom.ker ψ) hIm hQreg
  have hQchar : ∀ p : ℕ, p.Prime → (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∉ q.comap ψ := by
    intro p hp hpQ
    have hpq : (p : B) ∈ q := by rw [Ideal.mem_comap, map_natCast] at hpQ; exact hpQ
    have h1 : algebraMap B q.ResidueField (p : B) = 0 := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact hpq
    rw [map_natCast] at h1
    have : CharP q.ResidueField 0 := ringChar.of_eq h0
    have := (CharP.cast_eq_zero_iff q.ResidueField 0 p).mp h1
    exact hp.ne_zero (Nat.eq_zero_of_zero_dvd this)
  have := excellentInt_charZero_residue (q.comap ψ) hQchar
  have := excellentInt_essFiniteType_residue (q.comap ψ)
  have := excellentInt_formallySmooth_of_charZero
    (ResidueField (Localization.AtPrime (q.comap ψ)))
  obtain ⟨ρ, hρ⟩ := excellentInt_exists_jacobian_minor (q.comap ψ) g
    (fun j => hkerQ (hgI j)) hind
  obtain ⟨t, ht, hT⟩ := excellentInt_spread_span (RingHom.ker ψ) (q.comap ψ) g hgI hspan
  refine ⟨ψ (t * (Matrix.of fun i j => MvPolynomial.pderiv (ρ i) (g j)).det), fun hmem => ?_,
    fun z _ hz => ?_⟩
  · have h1 : t * (Matrix.of fun i j => MvPolynomial.pderiv (ρ i) (g j)).det ∈ q.comap ψ := hmem
    rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
    exacts [ht h2, hρ h2]
  · have : (z.comap ψ).IsPrime := Ideal.comap_isPrime ψ z
    have htz : t ∉ z.comap ψ := fun h1 => hz (by rw [map_mul]; exact z.mul_mem_right _ h1)
    have hdz : (Matrix.of fun i j => MvPolynomial.pderiv (ρ i) (g j)).det ∉ z.comap ψ :=
      fun h1 => hz (by rw [map_mul]; exact z.mul_mem_left _ h1)
    have hkerZ : RingHom.ker ψ ≤ z.comap ψ := fun x hx => by
      rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact z.zero_mem
    have hindZ := regularQuotient_independent_of_derivation (z.comap ψ) g
      (fun j => hkerZ (hgI j))
      (fun i => (MvPolynomial.pderiv (ρ i)).toLinearMap.toAddMonoidHom)
      (fun i a b => by simp [smul_eq_mul]) hdz
    have hgm : ∀ j, algebraMap _ (Localization.AtPrime (z.comap ψ)) (g j) ∈
        maximalIdeal (Localization.AtPrime (z.comap ψ)) := fun j => by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hkerZ (hgI j))
    obtain ⟨hreg, -⟩ := regularQuotient_of_independent
      (fun j => algebraMap _ (Localization.AtPrime (z.comap ψ)) (g j)) hgm hindZ
    rw [← hT (z.comap ψ) htz] at hreg
    obtain ⟨e⟩ := excellentInt_localization_quotient_equiv ψ hψ z
    exact IsRegularLocalRing.of_ringEquiv e

private theorem excellentInt_expand_sub_pow_dvd {n p : ℕ} (hp : p.Prime)
    (a : MvPolynomial (Fin n) (ULift.{u} ℤ)) :
    (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∣ MvPolynomial.expand p a - a ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.expand_C, ← map_pow, ← map_sub]
    have h1 : (p : ℤ) ∣ c.down - c.down ^ p := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card, sub_self]
    obtain ⟨k, hk⟩ := h1
    refine ⟨MvPolynomial.C (ULift.up k), ?_⟩
    rw [← map_natCast (MvPolynomial.C : ULift.{u} ℤ →+* MvPolynomial (Fin n) (ULift.{u} ℤ)),
      ← map_mul]
    congr 1
    apply ULift.ext
    simp [hk]
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
    rw [map_add, hr]
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y - a * b * r, by linear_combination hx + hy⟩
  | mul_X a i ha =>
    obtain ⟨x, hx⟩ := ha
    refine ⟨x * MvPolynomial.X i ^ p, ?_⟩
    rw [map_mul, MvPolynomial.expand_X, mul_pow]
    linear_combination (MvPolynomial.X i ^ p) * hx

private theorem excellentInt_exists_delta {n p : ℕ} (hp : p.Prime) :
    ∃ δ : MvPolynomial (Fin n) (ULift.{u} ℤ) → MvPolynomial (Fin n) (ULift.{u} ℤ),
      ∀ a, (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) * δ a = MvPolynomial.expand p a - a ^ p :=
  ⟨fun a => Classical.choose (excellentInt_expand_sub_pow_dvd hp a),
    fun a => (Classical.choose_spec (excellentInt_expand_sub_pow_dvd hp a)).symm⟩

section DeltaProps

variable {n p : ℕ} (hp : p.Prime)
  (δ : MvPolynomial (Fin n) (ULift.{u} ℤ) → MvPolynomial (Fin n) (ULift.{u} ℤ))
  (hδ : ∀ a, (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) * δ a = MvPolynomial.expand p a - a ^ p)

include hp in
private theorem excellentInt_natCast_ne_zero_mv : (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ≠ 0 := by
  intro h
  have h2 : (MvPolynomial.C (p : ULift.{u} ℤ) : MvPolynomial (Fin n) (ULift.{u} ℤ)) =
      MvPolynomial.C 0 := by
    rw [map_natCast, map_zero]; exact h
  have h3 := congrArg (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) (MvPolynomial.C_injective _ _ h2)
  rw [map_natCast, map_zero] at h3
  exact hp.ne_zero (by exact_mod_cast h3)

include hp hδ in
private theorem excellentInt_delta_add (a b : MvPolynomial (Fin n) (ULift.{u} ℤ)) :
    ∃ r, δ (a + b) = δ a + δ b - a * b * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
  refine ⟨r, mul_left_cancel₀ (excellentInt_natCast_ne_zero_mv hp) ?_⟩
  have h1 := hδ (a + b)
  rw [map_add, hr] at h1
  linear_combination h1 - hδ a - hδ b

include hp hδ in
private theorem excellentInt_delta_mul (a b : MvPolynomial (Fin n) (ULift.{u} ℤ)) :
    δ (a * b) = a ^ p * δ b + b ^ p * δ a + p * δ a * δ b := by
  have : IsDomain (ULift.{u} ℤ) :=
    Function.Injective.isDomain ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)
      ULift.ringEquiv.injective
  refine mul_left_cancel₀ (excellentInt_natCast_ne_zero_mv hp) ?_
  have hab := hδ (a * b)
  rw [map_mul] at hab
  linear_combination hab - (a ^ p + (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) * δ a) * hδ b -
    MvPolynomial.expand p b * hδ a

include hp hδ in
private theorem excellentInt_delta_zero : δ 0 = 0 := by
  have : IsDomain (ULift.{u} ℤ) :=
    Function.Injective.isDomain ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)
      ULift.ringEquiv.injective
  have h1 := hδ 0
  rw [map_zero, zero_pow hp.ne_zero, sub_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (excellentInt_natCast_ne_zero_mv hp)

include hp hδ in
private theorem excellentInt_delta_natCast :
    δ (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) = 1 - (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ^ (p - 1) := by
  have : IsDomain (ULift.{u} ℤ) :=
    Function.Injective.isDomain ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)
      ULift.ringEquiv.injective
  refine mul_left_cancel₀ (excellentInt_natCast_ne_zero_mv hp) ?_
  rw [hδ, map_natCast]
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
  conv_lhs => rw [hp1, pow_succ']
  rw [← hp1]
  ring

variable (Z : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Z.IsPrime]
  (hpZ : (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Z)

include hp hδ in
private theorem excellentInt_delta_add_mem {a : MvPolynomial (Fin n) (ULift.{u} ℤ)} (ha : a ∈ Z)
    (b : MvPolynomial (Fin n) (ULift.{u} ℤ)) : δ (a + b) - δ a - δ b ∈ Z := by
  obtain ⟨r, hr⟩ := excellentInt_delta_add hp δ hδ a b
  rw [hr, show δ a + δ b - a * b * r - δ a - δ b = -(a * (b * r)) by ring]
  exact Z.neg_mem (Z.mul_mem_right _ ha)

include hp hδ hpZ in
private theorem excellentInt_delta_mul_mem (a : MvPolynomial (Fin n) (ULift.{u} ℤ))
    {b : MvPolynomial (Fin n) (ULift.{u} ℤ)} (hb : b ∈ Z) : δ (a * b) - a ^ p * δ b ∈ Z := by
  rw [excellentInt_delta_mul hp δ hδ, show a ^ p * δ b + b ^ p * δ a + p * δ a * δ b - a ^ p * δ b =
    b ^ p * δ a + p * (δ a * δ b) by ring]
  exact Z.add_mem (Z.mul_mem_right _ (Z.pow_mem_of_mem hb _ hp.pos)) (Z.mul_mem_right _ hpZ)

include hp hδ hpZ in
private theorem excellentInt_delta_mem_of_mem_sq {E : MvPolynomial (Fin n) (ULift.{u} ℤ)}
    (hE : E ∈ Z ^ 2) : δ E ∈ Z := by
  rw [pow_two] at hE
  have key : E ∈ Z ∧ δ E ∈ Z := by
    refine Submodule.mul_induction_on hE (fun a ha b hb => ⟨Z.mul_mem_right _ ha, ?_⟩)
      (fun x y hx hy => ⟨Z.add_mem hx.1 hy.1, ?_⟩)
    · rw [excellentInt_delta_mul hp δ hδ]
      exact Z.add_mem (Z.add_mem (Z.mul_mem_right _ (Z.pow_mem_of_mem ha _ hp.pos))
        (Z.mul_mem_right _ (Z.pow_mem_of_mem hb _ hp.pos)))
        (Z.mul_mem_right _ (Z.mul_mem_right _ hpZ))
    · have h1 := excellentInt_delta_add_mem hp δ hδ Z hx.1 y
      have h2 := Z.add_mem h1 (Z.add_mem hx.2 hy.2)
      rwa [show δ (x + y) - δ x - δ y + (δ x + δ y) = δ (x + y) by ring] at h2
  exact key.2

include hp hδ hpZ in
private theorem excellentInt_delta_sum_mem {h : ℕ} (g e : Fin h → MvPolynomial (Fin n) (ULift.{u} ℤ))
    (hg : ∀ j, g j ∈ Z) : δ (∑ j, e j * g j) - ∑ j, e j ^ p * δ (g j) ∈ Z := by
  classical
  suffices H : ∀ s : Finset (Fin h), δ (∑ j ∈ s, e j * g j) - ∑ j ∈ s, e j ^ p * δ (g j) ∈ Z from
    H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [excellentInt_delta_zero hp δ hδ]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := excellentInt_delta_add_mem hp δ hδ Z (Z.mul_mem_left (e i) (hg i))
      (∑ j ∈ s, e j * g j)
    have h2 := excellentInt_delta_mul_mem hp δ hδ Z hpZ (e i) (hg i)
    have h3 := Z.add_mem (Z.add_mem h1 h2) ih
    convert h3 using 1
    ring

end DeltaProps

private theorem excellentInt_independent_of_rows {S : Type*} [CommRing S] (Z : Ideal S) [Z.IsPrime] {h p : ℕ}
    (g : Fin h → S) (r : Fin h → S → S)
    (hr1 : ∀ k, ∀ E ∈ Z ^ 2, r k E ∈ Z)
    (hr2 : ∀ k (e : Fin h → S), r k (∑ j, e j * g j) - ∑ j, e j ^ p * r k (g j) ∈ Z)
    (hdet : (Matrix.of fun k j => r k (g j)).det ∉ Z) :
    ∀ a : Fin h → Localization.AtPrime Z,
      ∑ j, a j * algebraMap S (Localization.AtPrime Z) (g j) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Z) ^ 2 →
      ∀ j, a j ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Z) := by
  classical
  intro a ha
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples Z.primeCompl Finset.univ a
  choose b hb using fun j => hint j (Finset.mem_univ j)
  have h1 : algebraMap S (Localization.AtPrime Z) (∑ j, b j * g j) ∈
      (Z ^ 2).map (algebraMap S (Localization.AtPrime Z)) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, map_sum]
    simp_rw [map_mul, hb, Algebra.smul_def, mul_assoc, ← Finset.mul_sum]
    exact Ideal.mul_mem_left _ _ ha
  rw [IsLocalization.mem_map_algebraMap_iff Z.primeCompl] at h1
  obtain ⟨⟨⟨x, hx⟩, ⟨m, hm⟩⟩, hxm⟩ := h1
  simp only at hxm
  rw [← map_mul, IsLocalization.eq_iff_exists Z.primeCompl] at hxm
  obtain ⟨⟨c, hc⟩, hc'⟩ := hxm
  simp only at hc'
  have hE : ∑ j, (c * m * b j) * g j ∈ Z ^ 2 := by
    have e1 : ∑ j, (c * m * b j) * g j = c * x := by
      rw [← hc', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hx
  have hrow : ∀ k, ∑ j, (c * m * b j) ^ p * r k (g j) ∈ Z := fun k => by
    have h2 := Z.sub_mem (hr1 k _ hE) (hr2 k fun j => c * m * b j)
    rwa [sub_sub_cancel] at h2
  let Wb : Matrix (Fin h) (Fin h) (S ⧸ Z) :=
    (Ideal.Quotient.mk Z).mapMatrix (Matrix.of fun k j => r k (g j))
  let v : Fin h → S ⧸ Z := fun j => Ideal.Quotient.mk Z ((c * m * b j) ^ p)
  have hWv : Wb.mulVec v = 0 := by
    ext k
    have h3 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hrow k)
    rw [map_sum] at h3
    simp only [Matrix.mulVec, dotProduct, Wb, v, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Pi.zero_apply]
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm]
  have hdv : Wb.det • v = 0 := by
    calc Wb.det • v = (Wb.adjugate * Wb).mulVec v := by
          rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Wb.adjugate.mulVec (Wb.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hWv, Matrix.mulVec_zero]
  have hdetb : Wb.det ≠ 0 := by
    intro h0
    rw [← RingHom.map_det] at h0
    exact hdet (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  intro j
  have h4 : Wb.det * v j = 0 := congrFun hdv j
  have h5 : v j = 0 := (mul_eq_zero.mp h4).resolve_left hdetb
  have h6 : c * m * b j ∈ Z :=
    (inferInstance : Z.IsPrime).mem_of_pow_mem p (Ideal.Quotient.eq_zero_iff_mem.mp h5)
  have h7 : b j ∈ Z := by
    rcases (inferInstance : Z.IsPrime).mem_or_mem h6 with h8 | h8
    · rcases (inferInstance : Z.IsPrime).mem_or_mem h8 with h9 | h9
      exacts [absurd h9 hc, absurd h9 hm]
    · exact h8
  have h8 : algebraMap S (Localization.AtPrime Z) (b j) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime Z) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ h7
  rw [hb j, Algebra.smul_def] at h8
  refine ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem h8).resolve_left fun h9 => ?_
  exact (IsLocalRing.mem_maximalIdeal _).mp h9
    (IsLocalization.map_units (Localization.AtPrime Z) (⟨s, hs⟩ : Z.primeCompl))

private theorem excellentInt_pderiv_mem_of_mem_sq {σ R : Type*} [CommRing R]
    (Z : Ideal (MvPolynomial σ R)) (i : σ) {E : MvPolynomial σ R} (hE : E ∈ Z ^ 2) :
    MvPolynomial.pderiv i E ∈ Z := by
  rw [pow_two] at hE
  refine Submodule.mul_induction_on hE (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Z.add_mem (Z.mul_mem_right _ ha) (Z.mul_mem_right _ hb)
  · rw [map_add]
    exact Z.add_mem hx hy

private theorem excellentInt_charP_quotient {S : Type*} [CommRing S] (Z : Ideal S) [Z.IsPrime]
    {p : ℕ} (hp : p.Prime) (hpZ : (p : S) ∈ Z) : CharP (S ⧸ Z) p :=
  (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Z)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpZ)

private theorem excellentInt_pderiv_pow_sum_mem {σ R : Type*} [CommRing R]
    (Z : Ideal (MvPolynomial σ R)) [Z.IsPrime] {p : ℕ} (hp : p.Prime)
    (hpZ : (p : MvPolynomial σ R) ∈ Z) {h : ℕ} (g e : Fin h → MvPolynomial σ R)
    (hg : ∀ j, g j ∈ Z) (i : σ) :
    (MvPolynomial.pderiv i (∑ j, e j * g j)) ^ p -
      ∑ j, e j ^ p * (MvPolynomial.pderiv i (g j)) ^ p ∈ Z := by
  have : Fact p.Prime := ⟨hp⟩
  have := excellentInt_charP_quotient Z hp hpZ
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_sum, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hg _), zero_mul, add_zero]
  rw [sum_pow_char]
  simp [mul_pow]

private theorem excellentInt_det_pow_mem_iff {S : Type*} [CommRing S] (Z : Ideal S) [Z.IsPrime]
    {p : ℕ} (hp : p.Prime) (hpZ : (p : S) ∈ Z) {h : ℕ} (A : Matrix (Fin h) (Fin h) S) :
    (Matrix.of fun k l => A k l ^ p).det ∈ Z ↔ A.det ∈ Z := by
  have : Fact p.Prime := ⟨hp⟩
  have := excellentInt_charP_quotient Z hp hpZ
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det,
    RingHom.map_det]
  have h1 : (Ideal.Quotient.mk Z).mapMatrix (Matrix.of fun k l => A k l ^ p) =
      (frobenius (S ⧸ Z) p).mapMatrix ((Ideal.Quotient.mk Z).mapMatrix A) := by
    ext k l
    simp [frobenius_def]
  rw [h1, ← RingHom.map_det, frobenius_def, pow_eq_zero_iff hp.ne_zero]

private def excellentIntModP (n p : ℕ) :
    MvPolynomial (Fin n) (ULift.{u} ℤ) →+* MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.map ((Int.castRingHom (ZMod p)).comp
    ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ))

private theorem excellentIntModP_surjective (n p : ℕ) :
    Function.Surjective (excellentIntModP.{u} n p) := by
  apply MvPolynomial.map_surjective
  intro x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨ULift.up k, rfl⟩

private theorem excellentIntModP_ker (n p : ℕ) :
    RingHom.ker (excellentIntModP.{u} n p) =
      Ideal.span {(p : MvPolynomial (Fin n) (ULift.{u} ℤ))} := by
  rw [excellentIntModP, MvPolynomial.ker_map]
  have h1 : RingHom.ker ((Int.castRingHom (ZMod p)).comp
      ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)) =
        Ideal.span {(p : ULift.{u} ℤ)} := by
    rw [← RingHom.comap_ker, ZMod.ker_intCastRingHom]
    have h2 : Ideal.comap ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)
        (Ideal.span {(p : ℤ)}) = (Ideal.span {(p : ℤ)}).map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm :=
      (Ideal.map_symm _).symm
    rw [h2, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [h1, Ideal.map_span, Set.image_singleton, map_natCast]

private theorem excellentInt_mem_span_sup_sq_of_pderiv {n p : ℕ} (hp : p.Prime) (Q : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ)))
    [Q.IsPrime] (hpQ : (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Q)
    (a : MvPolynomial (Fin n) (ULift.{u} ℤ)) (ha : a ∈ Q)
    (hd : ∀ i, MvPolynomial.pderiv i a ∈ Q) :
    algebraMap _ (Localization.AtPrime Q) a ∈
      Ideal.span {(p : Localization.AtPrime Q)} ⊔ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hπs := excellentIntModP_surjective.{u} n p
  have hker := excellentIntModP_ker.{u} n p
  have hkerQ : RingHom.ker (excellentIntModP.{u} n p) ≤ Q := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hpQ
  have hQb : (Q.map (excellentIntModP.{u} n p)).IsPrime :=
    Ideal.map_isPrime_of_surjective hπs hkerQ
  have hcomap : (Q.map (excellentIntModP.{u} n p)).comap (excellentIntModP.{u} n p) = Q := by
    rw [Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkerQ]
  have hπd : ∀ i (x : MvPolynomial (Fin n) (ULift.{u} ℤ)), excellentIntModP.{u} n p
      (MvPolynomial.pderiv i x) = MvPolynomial.pderiv i (excellentIntModP.{u} n p x) := by
    intro i x
    simp only [excellentIntModP, MvPolynomial.pderiv_map]
  obtain ⟨Qb, hQbp, rfl⟩ : ∃ Qb : Ideal (MvPolynomial (Fin n) (ZMod p)), Qb.IsPrime ∧
      Qb.comap (excellentIntModP.{u} n p) = Q := ⟨_, hQb, hcomap⟩
  have := hQbp
  have : Algebra.EssFiniteType (ZMod p) (ResidueField (Localization.AtPrime Qb)) := by
    have : Algebra.EssFiniteType (MvPolynomial (Fin n) (ZMod p)) (Localization.AtPrime Qb) :=
      Algebra.EssFiniteType.of_isLocalization _ Qb.primeCompl
    have : Algebra.EssFiniteType (ZMod p) (Localization.AtPrime Qb) :=
      Algebra.EssFiniteType.comp (ZMod p) (MvPolynomial (Fin n) (ZMod p)) _
    have : Algebra.FiniteType (Localization.AtPrime Qb) (ResidueField (Localization.AtPrime Qb)) :=
      Algebra.FiniteType.of_surjective
        (Algebra.ofId (Localization.AtPrime Qb) (ResidueField (Localization.AtPrime Qb)))
        residue_surjective
    exact Algebra.EssFiniteType.comp (ZMod p) (Localization.AtPrime Qb) _
  have hJ := excellentInt_mem_sq_of_pderiv Qb (excellentIntModP.{u} n p a) ha (fun i => by rw [← hπd]; exact hd i)
  obtain ⟨e, he⟩ := formalFibreTransfer_equiv (excellentIntModP.{u} n p) hπs Qb
    (RingHom.ker (excellentIntModP.{u} n p)) le_rfl
  have h0 : ((RingHom.ker (excellentIntModP.{u} n p)).map (excellentIntModP.{u} n p)).map
      (algebraMap _ (Localization.AtPrime Qb)) = ⊥ := by
    have h1 : (RingHom.ker (excellentIntModP.{u} n p)).map (excellentIntModP.{u} n p) = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact RingHom.mem_ker.mp hx
    rw [h1, Ideal.map_bot]
  let f : Localization.AtPrime (Qb.comap (excellentIntModP.{u} n p)) →+*
      Localization.AtPrime Qb :=
    (RingEquiv.quotientBot (Localization.AtPrime Qb)).toRingHom.comp
      ((Ideal.quotEquivOfEq h0).toRingHom.comp (e.toRingHom.comp (Ideal.Quotient.mk _)))
  have hfs : Function.Surjective f := by
    refine (RingEquiv.quotientBot _).surjective.comp ?_
    refine (Ideal.quotEquivOfEq h0).surjective.comp ?_
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  have hfa : f (algebraMap _ _ a) = algebraMap _ (Localization.AtPrime Qb)
      (excellentIntModP.{u} n p a) := by
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he]
    rfl
  have hmax : (maximalIdeal (Localization.AtPrime (Qb.comap (excellentIntModP.{u} n p)))).map f =
      maximalIdeal (Localization.AtPrime Qb) := map_maximalIdeal_of_surjective f hfs
  rw [← hmax, ← Ideal.map_pow, ← hfa] at hJ
  obtain ⟨x, hx, hfx⟩ := (Ideal.mem_map_iff_of_surjective f hfs).mp hJ
  have hkerf : algebraMap _ (Localization.AtPrime (Qb.comap (excellentIntModP.{u} n p))) a - x ∈
      Ideal.span {(p : Localization.AtPrime (Qb.comap (excellentIntModP.{u} n p)))} := by
    have h2 : f (algebraMap _ _ a - x) = 0 := by rw [map_sub, hfx, sub_self]
    have h3 : Ideal.Quotient.mk ((RingHom.ker (excellentIntModP.{u} n p)).map (algebraMap _ _))
        (algebraMap _ _ a - x) = 0 := by
      simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        map_eq_zero_iff _ (RingEquiv.injective _)] at h2
      exact h2
    rw [Ideal.Quotient.eq_zero_iff_mem, hker, Ideal.map_span, Set.image_singleton,
      map_natCast] at h3
    exact h3
  have e2 : algebraMap _ (Localization.AtPrime (Qb.comap (excellentIntModP.{u} n p))) a =
      (algebraMap _ _ a - x) + x := by ring
  rw [e2]
  exact Submodule.add_mem_sup hkerf hx

theorem excellentInt_regular_near_of_mem (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B]
    {p : ℕ} (hp : p.Prime) (q : Ideal B) [q.IsPrime] (hpq : (p : B) ∈ q)
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g ∉ q, ∀ (z : Ideal B) [z.IsPrime], (p : B) ∈ z → g ∉ z →
      IsRegularLocalRing (Localization.AtPrime z) := by
  classical
  obtain ⟨n, ψ, hψ⟩ := excellentInt_exists_surjective B
  have : (q.comap ψ).IsPrime := Ideal.comap_isPrime ψ q
  have hQreg : IsRegularLocalRing (Localization.AtPrime (q.comap ψ) ⧸
      (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ)))) := by
    obtain ⟨e⟩ := excellentInt_localization_quotient_equiv ψ hψ q
    exact IsRegularLocalRing.of_ringEquiv e.symm
  have hkerQ : RingHom.ker ψ ≤ q.comap ψ := fun x hx => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact q.zero_mem
  have hIm : (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ))) ≤
      maximalIdeal (Localization.AtPrime (q.comap ψ)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hkerQ
  obtain ⟨h, g, hgI, hind, hspan⟩ :=
    excellentInt_exists_independent_generators (RingHom.ker ψ) hIm hQreg
  have hpQ : (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ q.comap ψ := by
    rw [Ideal.mem_comap, map_natCast]; exact hpq
  obtain ⟨δ, hδ⟩ := excellentInt_exists_delta.{u} (n := n) hp

  have tail : ∀ {m : ℕ} (g' : Fin m → MvPolynomial (Fin n) (ULift.{u} ℤ))
      (r : Fin m → MvPolynomial (Fin n) (ULift.{u} ℤ) → MvPolynomial (Fin n) (ULift.{u} ℤ)),
      (∀ j, g' j ∈ RingHom.ker ψ) →
      (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ))) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime (q.comap ψ)) (g' j)) →
      (∀ (Z : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Z.IsPrime],
        (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Z →
        (∀ k, ∀ E ∈ Z ^ 2, r k E ∈ Z) ∧
        (∀ k (e : Fin m → MvPolynomial (Fin n) (ULift.{u} ℤ)), (∀ j, g' j ∈ Z) →
          r k (∑ j, e j * g' j) - ∑ j, e j ^ p * r k (g' j) ∈ Z)) →
      (Matrix.of fun k j => r k (g' j)).det ∉ q.comap ψ →
      ∃ gB ∉ q, ∀ (z : Ideal B) [z.IsPrime], (p : B) ∈ z → gB ∉ z →
        IsRegularLocalRing (Localization.AtPrime z) := by
    intro m g' r hg'I hspan' hrows hdet
    obtain ⟨t, ht, hT⟩ := excellentInt_spread_span (RingHom.ker ψ) (q.comap ψ) g' hg'I hspan'
    refine ⟨ψ (t * (Matrix.of fun k j => r k (g' j)).det), fun hmem => ?_, fun z _ hpz hz => ?_⟩
    · have h1 : t * (Matrix.of fun k j => r k (g' j)).det ∈ q.comap ψ := hmem
      rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
      exacts [ht h2, hdet h2]
    · have : (z.comap ψ).IsPrime := Ideal.comap_isPrime ψ z
      have hpZ : (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ z.comap ψ := by
        rw [Ideal.mem_comap, map_natCast]; exact hpz
      have htz : t ∉ z.comap ψ := fun h1 => hz (by rw [map_mul]; exact z.mul_mem_right _ h1)
      have hdz : (Matrix.of fun k j => r k (g' j)).det ∉ z.comap ψ :=
        fun h1 => hz (by rw [map_mul]; exact z.mul_mem_left _ h1)
      have hkerZ : RingHom.ker ψ ≤ z.comap ψ := fun x hx => by
        rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]; exact z.zero_mem
      obtain ⟨hr1, hr2⟩ := hrows (z.comap ψ) hpZ
      have hindZ := excellentInt_independent_of_rows (z.comap ψ) g' r hr1
        (fun k e => hr2 k e fun j => hkerZ (hg'I j)) hdz
      have hgm : ∀ j, algebraMap _ (Localization.AtPrime (z.comap ψ)) (g' j) ∈
          maximalIdeal (Localization.AtPrime (z.comap ψ)) := fun j => by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ (hkerZ (hg'I j))
      obtain ⟨hreg, -⟩ := regularQuotient_of_independent
        (fun j => algebraMap _ (Localization.AtPrime (z.comap ψ)) (g' j)) hgm hindZ
      rw [← hT (z.comap ψ) htz] at hreg
      obtain ⟨e⟩ := excellentInt_localization_quotient_equiv ψ hψ z
      exact IsRegularLocalRing.of_ringEquiv e

  have hrowsD : ∀ {m m2 : ℕ} (ρ : Fin m → Fin n) (Z : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ)))
      [Z.IsPrime], (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Z →
      (∀ k, ∀ E ∈ Z ^ 2, (MvPolynomial.pderiv (ρ k) E) ^ p ∈ Z) ∧
      (∀ k (g' e : Fin m2 → MvPolynomial (Fin n) (ULift.{u} ℤ)), (∀ j, g' j ∈ Z) →
        (MvPolynomial.pderiv (ρ k) (∑ j, e j * g' j)) ^ p -
          ∑ j, e j ^ p * (MvPolynomial.pderiv (ρ k) (g' j)) ^ p ∈ Z) := by
    intro m m2 ρ Z _ hpZ
    exact ⟨fun k E hE => Z.pow_mem_of_mem (excellentInt_pderiv_mem_of_mem_sq Z (ρ k) hE) _ hp.pos,
      fun k g' e hg => excellentInt_pderiv_pow_sum_mem Z hp hpZ g' e hg (ρ k)⟩
  let κS : MvPolynomial (Fin n) (ULift.{u} ℤ) →+* ResidueField (Localization.AtPrime (q.comap ψ)) :=
    (residue (Localization.AtPrime (q.comap ψ))).comp (algebraMap _ (Localization.AtPrime (q.comap ψ)))
  have hκ : ∀ c, κS c = 0 ↔ c ∈ q.comap ψ := by
    intro c
    show residue _ (algebraMap _ (Localization.AtPrime (q.comap ψ)) c) = 0 ↔ _
    have hU := Localization.AtPrime.under_maximalIdeal (I := q.comap ψ)
    rw [residue_eq_zero_iff]
    constructor
    · intro h1; rw [← hU]; exact h1
    · intro h1; rw [← hU] at h1; exact h1

  have hminor : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) (ULift.{u} ℤ))),
      (κS.mapMatrix A).det ≠ 0 → A.det ∉ q.comap ψ := by
    intro m A hA h1
    apply hA
    rw [← RingHom.map_det]
    exact (hκ _).mpr h1
  let Mb : Matrix (Fin n) (Fin h) (ResidueField (Localization.AtPrime (q.comap ψ))) :=
    fun i j => κS (MvPolynomial.pderiv i (g j))
  by_cases hli : LinearIndependent (ResidueField (Localization.AtPrime (q.comap ψ)))
    fun j i => Mb i j
  · obtain ⟨ρ, hρ⟩ := excellentInt_exists_minor Mb hli
    have hΔ : (Matrix.of fun k j => MvPolynomial.pderiv (ρ k) (g j)).det ∉ q.comap ψ := by
      refine hminor _ ?_
      convert hρ using 2
      ext i j; rfl
    refine tail g (fun k x => (MvPolynomial.pderiv (ρ k) x) ^ p) hgI hspan
      (fun Z _ hpZ => ⟨(hrowsD (m2 := 0) ρ Z hpZ).1, fun k e hg => (hrowsD ρ Z hpZ).2 k g e hg⟩) ?_
    intro h1
    exact hΔ ((excellentInt_det_pow_mem_iff (q.comap ψ) hp hpQ
      (Matrix.of fun k j => MvPolynomial.pderiv (ρ k) (g j))).mp h1)
  · rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨c, hc, j0, hj0⟩ := hli
    choose x hx using fun j =>
      residue_surjective (R := Localization.AtPrime (q.comap ψ)) (c j)
    obtain ⟨⟨s, hs⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples (q.comap ψ).primeCompl Finset.univ x
    choose a ha using fun j => hint j (Finset.mem_univ j)
    have hsP : κS s ≠ 0 := fun h0 => hs ((hκ s).mp h0)
    have hres : ∀ j, κS (a j) = κS s * c j := by
      intro j
      show residue _ (algebraMap _ (Localization.AtPrime (q.comap ψ)) (a j)) =
        residue _ (algebraMap _ (Localization.AtPrime (q.comap ψ)) s) * c j
      rw [ha j, Algebra.smul_def, map_mul, hx j]
    have haj0 : a j0 ∉ q.comap ψ := fun h0 => by
      have h1 := (hκ _).mpr h0
      rw [hres] at h1
      exact mul_ne_zero hsP hj0 h1
    have hrow : ∀ i, ∑ j, a j * MvPolynomial.pderiv i (g j) ∈ q.comap ψ := by
      intro i
      rw [← hκ, map_sum]
      simp_rw [map_mul, hres, mul_assoc, ← Finset.mul_sum]
      have h2 : ∑ j, c j * κS (MvPolynomial.pderiv i (g j)) = 0 := by
        simpa [Mb, Finset.sum_apply] using congrFun hc i
      rw [h2, mul_zero]
    have hFI : ∑ j, a j * g j ∈ RingHom.ker ψ :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgI j)
    have hFd : ∀ i, MvPolynomial.pderiv i (∑ j, a j * g j) ∈ q.comap ψ := by
      intro i
      simp only [map_sum, Derivation.leibniz, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      exact Ideal.add_mem _ (hrow i)
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hkerQ (hgI j)))
    have hF1 := excellentInt_mem_span_sup_sq_of_pderiv hp (q.comap ψ) hpQ _ (hkerQ hFI) hFd
    obtain ⟨u0, hu0, w, hw, huw⟩ := Submodule.mem_sup.mp hF1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hu0
    have hpm : (p : Localization.AtPrime (q.comap ψ)) ∈
        maximalIdeal (Localization.AtPrime (q.comap ψ)) := by
      rw [← map_natCast (algebraMap (MvPolynomial (Fin n) (ULift.{u} ℤ))
        (Localization.AtPrime (q.comap ψ))), ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hpQ
    have hamem : ∀ b : MvPolynomial (Fin n) (ULift.{u} ℤ),
        algebraMap _ (Localization.AtPrime (q.comap ψ)) b ∈
          maximalIdeal (Localization.AtPrime (q.comap ψ)) → b ∈ q.comap ψ :=
      fun b h1 => (hκ _).mp ((residue_eq_zero_iff _).mpr h1)
    have hy : y ∉ maximalIdeal (Localization.AtPrime (q.comap ψ)) := by
      intro hym
      have h1 : algebraMap _ (Localization.AtPrime (q.comap ψ)) (∑ j, a j * g j) ∈
          maximalIdeal (Localization.AtPrime (q.comap ψ)) ^ 2 := by
        rw [← huw]
        refine Ideal.add_mem _ ?_ hw
        rw [pow_two]
        exact Ideal.mul_mem_mul hym hpm
      rw [map_sum] at h1
      simp_rw [map_mul] at h1
      exact haj0 (hamem _ (hind _ h1 j0))
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := j0.pos; omega⟩

    have hli' : LinearIndependent (ResidueField (Localization.AtPrime (q.comap ψ)))
        fun l i => Mb i (j0.succAbove l) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      by_contra hne
      rw [not_forall] at hne
      obtain ⟨l0, hl0⟩ := hne
      choose x' hx' using fun l =>
        residue_surjective (R := Localization.AtPrime (q.comap ψ)) (d l)
      obtain ⟨⟨s', hs'⟩, hint'⟩ :=
        IsLocalization.exist_integer_multiples (q.comap ψ).primeCompl Finset.univ x'
      choose b hb using fun l => hint' l (Finset.mem_univ l)
      have hsP' : κS s' ≠ 0 := fun h0 => hs' ((hκ s').mp h0)
      have hres' : ∀ l, κS (b l) = κS s' * d l := by
        intro l
        show residue _ (algebraMap _ (Localization.AtPrime (q.comap ψ)) (b l)) =
          residue _ (algebraMap _ (Localization.AtPrime (q.comap ψ)) s') * d l
        rw [hb l, Algebra.smul_def, map_mul, hx' l]
      have hbl0 : b l0 ∉ q.comap ψ := fun h0 => by
        have h1 := (hκ _).mpr h0
        rw [hres'] at h1
        exact mul_ne_zero hsP' hl0 h1
      have hrow' : ∀ i, ∑ l, b l * MvPolynomial.pderiv i (g (j0.succAbove l)) ∈ q.comap ψ := by
        intro i
        rw [← hκ, map_sum]
        simp_rw [map_mul, hres', mul_assoc, ← Finset.mul_sum]
        have h2 : ∑ l, d l * κS (MvPolynomial.pderiv i (g (j0.succAbove l))) = 0 := by
          simpa [Mb, Finset.sum_apply] using congrFun hd i
        rw [h2, mul_zero]
      have hGQ : ∑ l, b l * g (j0.succAbove l) ∈ q.comap ψ :=
        Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hkerQ (hgI _))
      have hGd : ∀ i, MvPolynomial.pderiv i (∑ l, b l * g (j0.succAbove l)) ∈ q.comap ψ := by
        intro i
        simp only [map_sum, Derivation.leibniz, smul_eq_mul]
        rw [Finset.sum_add_distrib]
        exact Ideal.add_mem _ (hrow' i)
          (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hkerQ (hgI _)))
      have hG1 := excellentInt_mem_span_sup_sq_of_pderiv hp (q.comap ψ) hpQ _ hGQ hGd
      obtain ⟨u1, hu1, w', hw', huw'⟩ := Submodule.mem_sup.mp hG1
      obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.mp hu1
      have hβ : ∑ j, (Fin.insertNth (α := fun _ => Localization.AtPrime (q.comap ψ)) j0
          (y' * algebraMap _ _ (a j0)) (fun l => y' * algebraMap _ _ (a (j0.succAbove l)) -
            y * algebraMap _ _ (b l))) j * algebraMap _ (Localization.AtPrime (q.comap ψ)) (g j) =
          y' * w - y * w' := by
        have e1 : y' * w - y * w' =
            y' * algebraMap _ (Localization.AtPrime (q.comap ψ)) (∑ j, a j * g j) -
              y * algebraMap _ (Localization.AtPrime (q.comap ψ)) (∑ l, b l * g (j0.succAbove l)) := by
          rw [← huw, ← huw']
          ring
        rw [e1, Fin.sum_univ_succAbove _ j0, map_sum, map_sum, Fin.sum_univ_succAbove _ j0]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, map_mul]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun l _ => by ring
      have hβm := hβ ▸ Ideal.sub_mem _ (Ideal.mul_mem_left _ y' hw) (Ideal.mul_mem_left _ y hw')
      have h1 := hind _ hβm j0
      simp only [Fin.insertNth_apply_same] at h1
      have hy' : y' ∈ maximalIdeal (Localization.AtPrime (q.comap ψ)) :=
        ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h1).resolve_right
          fun h2 => haj0 (hamem _ h2)
      have hGm : algebraMap _ (Localization.AtPrime (q.comap ψ))
          (∑ l, b l * g (j0.succAbove l)) ∈ maximalIdeal (Localization.AtPrime (q.comap ψ)) ^ 2 := by
        rw [← huw']
        refine Ideal.add_mem _ ?_ hw'
        rw [pow_two]
        exact Ideal.mul_mem_mul hy' hpm
      have hγ : ∑ j, (Fin.insertNth (α := fun _ => Localization.AtPrime (q.comap ψ)) j0 0
          (fun l => algebraMap _ _ (b l))) j * algebraMap _ (Localization.AtPrime (q.comap ψ)) (g j) =
          algebraMap _ (Localization.AtPrime (q.comap ψ)) (∑ l, b l * g (j0.succAbove l)) := by
        rw [Fin.sum_univ_succAbove _ j0, map_sum]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, zero_add,
          map_mul]
      have h2 := hind _ (hγ ▸ hGm) (j0.succAbove l0)
      simp only [Fin.insertNth_apply_succAbove] at h2
      exact hbl0 (hamem _ h2)
    obtain ⟨ρ, hρ⟩ := excellentInt_exists_minor (fun i l => Mb i (j0.succAbove l)) hli'
    have hΔ' : (Matrix.of fun k l => MvPolynomial.pderiv (ρ k) (g (j0.succAbove l))).det ∉
        q.comap ψ := by
      refine hminor _ ?_
      convert hρ using 2
      ext i j; rfl

    obtain ⟨⟨y0, ⟨s1, hs1⟩⟩, hy0⟩ := IsLocalization.mk'_surjective (q.comap ψ).primeCompl y
    have hs1P : algebraMap _ (Localization.AtPrime (q.comap ψ)) s1 * y =
        algebraMap _ (Localization.AtPrime (q.comap ψ)) y0 := by
      rw [← hy0]
      exact IsLocalization.mk'_spec' (Localization.AtPrime (q.comap ψ)) y0 ⟨s1, hs1⟩
    have hy0Q : y0 ∉ q.comap ψ := by
      intro h1
      apply hy
      have h2 : algebraMap _ (Localization.AtPrime (q.comap ψ)) y0 ∈
          maximalIdeal (Localization.AtPrime (q.comap ψ)) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ h1
      rw [← hs1P] at h2
      refine ((maximalIdeal.isMaximal _).isPrime.mem_or_mem h2).resolve_left fun h3 => ?_
      exact (mem_maximalIdeal _).mp h3
        (IsLocalization.map_units (Localization.AtPrime (q.comap ψ)) (⟨s1, hs1⟩ : (q.comap ψ).primeCompl))
    have hE0 : algebraMap _ (Localization.AtPrime (q.comap ψ))
        (s1 * ∑ j, a j * g j - y0 * p) ∈ ((q.comap ψ) ^ 2).map (algebraMap _ _) := by
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, map_sub, map_mul, map_mul,
        map_natCast, ← huw, mul_add, ← mul_assoc, hs1P, add_sub_right_comm, sub_self, zero_add]
      exact Ideal.mul_mem_left _ _ hw
    rw [IsLocalization.mem_map_algebraMap_iff (q.comap ψ).primeCompl] at hE0
    obtain ⟨⟨⟨x0, hx0⟩, ⟨m0, hm0⟩⟩, hxm0⟩ := hE0
    simp only at hxm0
    rw [← map_mul, IsLocalization.eq_iff_exists (q.comap ψ).primeCompl] at hxm0
    obtain ⟨⟨c0, hc0⟩, hc0'⟩ := hxm0
    simp only at hc0'
    have hG1e : c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p ∈ (q.comap ψ) ^ 2 := by
      have e1 : c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p =
          c0 * ((s1 * ∑ j, a j * g j - y0 * p) * m0) := by ring
      rw [e1, hc0']
      exact Ideal.mul_mem_left _ _ hx0
    have hnot : ∀ {u v : MvPolynomial (Fin n) (ULift.{u} ℤ)}, u ∉ q.comap ψ → v ∉ q.comap ψ →
        u * v ∉ q.comap ψ := fun hu hv h1 =>
      (Ideal.IsPrime.mem_or_mem inferInstance h1).elim hu hv
    have hw1 : c0 * m0 * y0 ∉ q.comap ψ := hnot (hnot hc0 hm0) hy0Q
    have ht0a : c0 * m0 * s1 * a j0 ∉ q.comap ψ := hnot (hnot (hnot hc0 hm0) hs1) haj0
    have hG1I : c0 * m0 * s1 * ∑ j, a j * g j ∈ RingHom.ker ψ := Ideal.mul_mem_left _ _ hFI
    have hG1d : ∀ i, MvPolynomial.pderiv i (c0 * m0 * s1 * ∑ j, a j * g j) ∈ q.comap ψ := by
      intro i
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hFd i))
        (Ideal.mul_mem_right _ _ (hkerQ hFI))
    have hδG1 : δ (c0 * m0 * s1 * ∑ j, a j * g j) ∉ q.comap ψ := by
      intro h1
      have k1 := excellentInt_delta_add_mem hp δ hδ (q.comap ψ)
        ((q.comap ψ).mul_mem_left (c0 * m0 * y0) hpQ)
        (c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p)
      have k2 := excellentInt_delta_mem_of_mem_sq hp δ hδ (q.comap ψ) hpQ hG1e
      have k3 := excellentInt_delta_mul_mem hp δ hδ (q.comap ψ) hpQ (c0 * m0 * y0) hpQ
      rw [excellentInt_delta_natCast hp δ hδ] at k3
      have k4 : (c0 * m0 * y0) ^ p * (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ^ (p - 1) ∈
          q.comap ψ :=
        (q.comap ψ).mul_mem_left _ ((q.comap ψ).pow_mem_of_mem hpQ _ (by have := hp.two_le; omega))
      rw [show c0 * m0 * y0 * p + (c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p) =
        c0 * m0 * s1 * ∑ j, a j * g j by ring] at k1
      have k5 : (c0 * m0 * y0) ^ p ∈ q.comap ψ := by
        have e1 : (c0 * m0 * y0) ^ p =
            δ (c0 * m0 * s1 * ∑ j, a j * g j) -
              (δ (c0 * m0 * s1 * ∑ j, a j * g j) - δ (c0 * m0 * y0 * p) -
                δ (c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p)) -
              δ (c0 * m0 * s1 * ∑ j, a j * g j - c0 * m0 * y0 * p) -
              (δ (c0 * m0 * y0 * p) - (c0 * m0 * y0) ^ p * (1 - (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ^ (p - 1))) +
              (c0 * m0 * y0) ^ p * (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ^ (p - 1) := by
          ring
        rw [e1]
        exact (q.comap ψ).add_mem ((q.comap ψ).sub_mem ((q.comap ψ).sub_mem
          ((q.comap ψ).sub_mem h1 k1) k2) k3) k4
      exact hw1 ((inferInstance : (q.comap ψ).IsPrime).mem_of_pow_mem p k5)
    obtain ⟨g', hg'0, hg's⟩ : ∃ g' : Fin (h' + 1) → MvPolynomial (Fin n) (ULift.{u} ℤ),
        g' j0 = c0 * m0 * s1 * ∑ j, a j * g j ∧ ∀ l, g' (j0.succAbove l) = g (j0.succAbove l) :=
      ⟨Function.update g j0 (c0 * m0 * s1 * ∑ j, a j * g j), Function.update_self _ _ _,
        fun l => Function.update_of_ne (Fin.succAbove_ne j0 l) _ _⟩
    obtain ⟨r, hr0, hrs⟩ : ∃ r : Fin (h' + 1) → MvPolynomial (Fin n) (ULift.{u} ℤ) →
        MvPolynomial (Fin n) (ULift.{u} ℤ), r j0 = δ ∧
        ∀ k, r (j0.succAbove k) = fun x => (MvPolynomial.pderiv (ρ k) x) ^ p :=
      ⟨Fin.insertNth (α := fun _ => MvPolynomial (Fin n) (ULift.{u} ℤ) →
          MvPolynomial (Fin n) (ULift.{u} ℤ)) j0 δ fun k x => (MvPolynomial.pderiv (ρ k) x) ^ p,
        Fin.insertNth_apply_same _ _ _, fun k => Fin.insertNth_apply_succAbove _ _ _ _⟩
    have hg'I : ∀ j, g' j ∈ RingHom.ker ψ := by
      intro j
      rcases Fin.eq_self_or_eq_succAbove j0 j with rfl | ⟨l, rfl⟩
      · rw [hg'0]; exact hG1I
      · rw [hg's]; exact hgI _
    have hspan' : (RingHom.ker ψ).map (algebraMap _ (Localization.AtPrime (q.comap ψ))) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime (q.comap ψ)) (g' j)) := by
      apply le_antisymm
      · rw [hspan, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rcases Fin.eq_self_or_eq_succAbove j0 j with hj | ⟨l, rfl⟩
        · dsimp only
          rw [hj]
          have hu : IsUnit (algebraMap _ (Localization.AtPrime (q.comap ψ))
              (c0 * m0 * s1 * a j0)) :=
            IsLocalization.map_units (Localization.AtPrime (q.comap ψ))
              (⟨_, ht0a⟩ : (q.comap ψ).primeCompl)
          refine (Ideal.unit_mul_mem_iff_mem _ hu).mp ?_
          have hsum : ∑ l, algebraMap _ (Localization.AtPrime (q.comap ψ))
              (c0 * m0 * s1 * a (j0.succAbove l)) *
                algebraMap _ (Localization.AtPrime (q.comap ψ)) (g' (j0.succAbove l)) =
              algebraMap _ (Localization.AtPrime (q.comap ψ)) (c0 * m0 * s1) *
                ∑ l, algebraMap _ (Localization.AtPrime (q.comap ψ)) (a (j0.succAbove l)) *
                  algebraMap _ (Localization.AtPrime (q.comap ψ)) (g (j0.succAbove l)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [hg's, map_mul]; ring
          have e1 : algebraMap _ (Localization.AtPrime (q.comap ψ)) (c0 * m0 * s1 * a j0) *
              algebraMap _ (Localization.AtPrime (q.comap ψ)) (g j0) =
              algebraMap _ (Localization.AtPrime (q.comap ψ)) (g' j0) -
                ∑ l, algebraMap _ (Localization.AtPrime (q.comap ψ))
                  (c0 * m0 * s1 * a (j0.succAbove l)) *
                    algebraMap _ (Localization.AtPrime (q.comap ψ)) (g' (j0.succAbove l)) := by
            rw [hsum, hg'0, Fin.sum_univ_succAbove _ j0]
            simp only [map_mul, map_add, map_sum]
            ring
          rw [e1]
          exact Ideal.sub_mem _ (Ideal.subset_span ⟨j0, rfl⟩)
            (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))
        · dsimp only
          rw [← hg's]
          exact Ideal.subset_span ⟨_, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.mem_map_of_mem _ (hg'I j)
    have hrows : ∀ (Z : Ideal (MvPolynomial (Fin n) (ULift.{u} ℤ))) [Z.IsPrime],
        (p : MvPolynomial (Fin n) (ULift.{u} ℤ)) ∈ Z →
        (∀ k, ∀ E ∈ Z ^ 2, r k E ∈ Z) ∧
        (∀ k (e : Fin (h' + 1) → MvPolynomial (Fin n) (ULift.{u} ℤ)), (∀ j, g' j ∈ Z) →
          r k (∑ j, e j * g' j) - ∑ j, e j ^ p * r k (g' j) ∈ Z) := by
      intro Z _ hpZ
      refine ⟨fun k E hE => ?_, fun k e hg => ?_⟩
      · rcases Fin.eq_self_or_eq_succAbove j0 k with rfl | ⟨k', rfl⟩
        · rw [hr0]; exact excellentInt_delta_mem_of_mem_sq hp δ hδ Z hpZ hE
        · rw [hrs]; exact (hrowsD (m2 := 0) ρ Z hpZ).1 k' E hE
      · rcases Fin.eq_self_or_eq_succAbove j0 k with rfl | ⟨k', rfl⟩
        · rw [hr0]; exact excellentInt_delta_sum_mem hp δ hδ Z hpZ g' e hg
        · rw [hrs]; exact (hrowsD ρ Z hpZ).2 k' g' e hg
    have hdet : (Matrix.of fun k j => r k (g' j)).det ∉ q.comap ψ := by
      intro h1
      rw [Matrix.det_succ_column _ j0, Fin.sum_univ_succAbove _ j0] at h1
      have hrest : ∑ k : Fin h', (-1 : MvPolynomial (Fin n) (ULift.{u} ℤ)) ^
          ((j0.succAbove k : ℕ) + (j0 : ℕ)) *
          (Matrix.of fun k j => r k (g' j)) (j0.succAbove k) j0 *
          ((Matrix.of fun k j => r k (g' j)).submatrix (j0.succAbove k).succAbove
            j0.succAbove).det ∈ q.comap ψ := by
        refine Ideal.sum_mem _ fun k _ => ?_
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
        rw [Matrix.of_apply, hrs, hg'0]
        exact (q.comap ψ).pow_mem_of_mem (hG1d (ρ k)) _ hp.pos
      have h2 := (q.comap ψ).sub_mem h1 hrest
      rw [add_sub_cancel_right, Matrix.of_apply, hr0, hg'0] at h2
      have hsub : (Matrix.of fun k j => r k (g' j)).submatrix j0.succAbove j0.succAbove =
          Matrix.of fun k l => (MvPolynomial.pderiv (ρ k) (g (j0.succAbove l))) ^ p := by
        ext k l
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hrs, hg's]
      rw [hsub, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h2
      rcases (inferInstance : (q.comap ψ).IsPrime).mem_or_mem h2 with h3 | h3
      · exact hδG1 h3
      · exact hΔ' ((excellentInt_det_pow_mem_iff (q.comap ψ) hp hpQ
          (Matrix.of fun k l => MvPolynomial.pderiv (ρ k) (g (j0.succAbove l)))).mp h3)
    exact tail g' r hg'I hspan' hrows hdet

theorem excellentInt_localization_isRegularLocalRing_of_le (B : Type u) [CommRing B]
    [Algebra.FiniteType ℤ B] (q : Ideal B) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) (y : Ideal B) [y.IsPrime] (hyq : y ≤ q) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  exact regularGeneralisation_of_le B (excellentInt_isGRing B)
    (fun q' _ hq' h0 => excellentInt_regular_near_of_charZero B q' hq' h0)
    (fun p hp q' _ hpq hq' => excellentInt_regular_near_of_mem B hp q' hpq hq') q hq y hyq

theorem excellentInt_regular_near_of_not_mem (B : Type u) [CommRing B]
    [Algebra.FiniteType ℤ B] {p : ℕ} (hp : p.Prime) (q : Ideal B) [q.IsPrime]
    (hpq : (p : B) ∈ q) (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g ∉ q, ∀ (y : Ideal B) [y.IsPrime], (p : B) ∉ y → g ∉ y →
      IsRegularLocalRing (Localization.AtPrime y) := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  let K : Ideal B := Ideal.span {f | ∀ (y : Ideal B) [y.IsPrime], f ∉ y →
    IsRegularLocalRing (Localization.AtPrime y)}
  have hK : ∀ (y : Ideal B) [y.IsPrime], ¬ K ≤ y → IsRegularLocalRing (Localization.AtPrime y) := by
    intro y _ hy
    by_contra hreg
    apply hy
    rw [Ideal.span_le]
    intro f hf
    by_contra hfy
    exact hreg (hf y hfy)
  have hcop : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : B) ∈ q → ℓ = p := by
    intro ℓ hℓ hℓq
    by_contra hne
    have hc : IsCoprime (ℓ : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hℓ hp).mpr hne)
    obtain ⟨u, v, huv⟩ := hc
    apply (inferInstance : q.IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 := congrArg (Int.cast : ℤ → B) huv
    push_cast at h1
    rw [← h1]
    exact q.add_mem (q.mul_mem_left _ hℓq) (q.mul_mem_left _ hpq)
  have hmin : ∀ P ∈ K.minimalPrimes, (p : B) ∉ P → ¬ P ≤ q := by
    intro P hP hpP hPq
    have : P.IsPrime := hP.1.1
    have hregP := excellentInt_localization_isRegularLocalRing_of_le B q hq P hPq
    have h0 : ringChar P.ResidueField = 0 := by
      rcases CharP.char_is_prime_or_zero P.ResidueField (ringChar P.ResidueField) with hℓ | h0
      · exfalso
        have hℓP : ((ringChar P.ResidueField : ℕ) : B) ∈ P := by
          have h1 : algebraMap B P.ResidueField (ringChar P.ResidueField : ℕ) = 0 := by
            rw [map_natCast]; exact ringChar.Nat.cast_ringChar
          rwa [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at h1
        have h2 := hcop _ hℓ (hPq hℓP)
        rw [h2] at hℓP
        exact hpP hℓP
      · exact h0
    obtain ⟨f, hfP, hf⟩ := excellentInt_regular_near_of_charZero B P hregP h0
    exact hfP (hP.1.2 (Ideal.subset_span (fun y _ hy => hf y hy)))
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B K
  have hb : ∀ P : Ideal B, ∃ b : B, (P ∈ K.minimalPrimes → (p : B) ∉ P → b ∈ P ∧ b ∉ q) := by
    intro P
    by_cases h : P ∈ K.minimalPrimes ∧ (p : B) ∉ P
    · obtain ⟨b, hbP, hbq⟩ := Set.not_subset.mp (hmin P h.1 h.2)
      exact ⟨b, fun _ _ => ⟨hbP, hbq⟩⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose b hb using hb
  let F := hfin.toFinset.filter fun P => (p : B) ∉ P
  let g := ∏ P ∈ F, b P
  have hgq : g ∉ q := by
    intro h1
    obtain ⟨P, hPF, hPq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := ‹q.IsPrime›)).mp h1
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hPF
    exact (hb P hPF.1 hPF.2).2 hPq
  have hc : (p : B) * g ∈ K.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro P hP
    by_cases hpP : (p : B) ∈ P
    · exact P.mul_mem_right _ hpP
    · have hPF : P ∈ F := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hP, hpP⟩
      exact P.mul_mem_left _ (P.mem_of_dvd (Finset.dvd_prod_of_mem b hPF) (hb P hP hpP).1)
  obtain ⟨m, hm⟩ := hc
  refine ⟨g, hgq, fun y _ hpy hgy => hK y fun hKy => ?_⟩
  have h1 := (inferInstance : y.IsPrime).mem_of_pow_mem m (hKy hm)
  rcases (inferInstance : y.IsPrime).mem_or_mem h1 with h2 | h2
  exacts [hpy h2, hgy h2]

theorem excellentInt_localization_isRegularLocalRing_of_curve (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (y : Ideal R) [y.IsPrime] (hdim : ringKrullDim (R ⧸ y) = 1)
    (hfin : Module.Finite (R ⧸ y) (integralClosure (R ⧸ y) (FractionRing (R ⧸ y))))
    (hloc : IsLocalRing (integralClosure (R ⧸ y) (FractionRing (R ⧸ y)))) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  exact regularGeneralisation_of_curve R y hdim hfin hloc

theorem excellentInt_isJTwoRing (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] :
    IsJTwoRing B := by
  intro B' _ _ _
  have : Algebra.FiniteType ℤ B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hz' : IsRegularLocalRing (Localization.AtPrime z.asIdeal) := hz
  obtain ⟨g, hg, hgreg⟩ : ∃ g ∉ z.asIdeal, ∀ (y : Ideal B') [y.IsPrime], g ∉ y →
      IsRegularLocalRing (Localization.AtPrime y) := by
    rcases CharP.char_is_prime_or_zero z.asIdeal.ResidueField
      (ringChar z.asIdeal.ResidueField) with hp | h0
    · have hpz : ((ringChar z.asIdeal.ResidueField : ℕ) : B') ∈ z.asIdeal := by
        have : algebraMap B' z.asIdeal.ResidueField (ringChar z.asIdeal.ResidueField : ℕ) = 0 := by
          rw [map_natCast]; exact ringChar.Nat.cast_ringChar
        rwa [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at this
      obtain ⟨g1, hg1, h1⟩ := excellentInt_regular_near_of_mem B' hp z.asIdeal hpz hz'
      obtain ⟨g2, hg2, h2⟩ := excellentInt_regular_near_of_not_mem B' hp z.asIdeal hpz hz'
      refine ⟨g1 * g2, fun h => (z.isPrime.mem_or_mem h).elim hg1 hg2, fun y _ hy => ?_⟩
      have hy1 : g1 ∉ y := fun h => hy (y.mul_mem_right _ h)
      have hy2 : g2 ∉ y := fun h => hy (y.mul_mem_left _ h)
      by_cases hpy : ((ringChar z.asIdeal.ResidueField : ℕ) : B') ∈ y
      · exact h1 y hpy hy1
      · exact h2 y hpy hy2
    · exact excellentInt_regular_near_of_charZero B' z.asIdeal hz' h0
  refine ⟨(PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B')), fun y hy => ?_,
    PrimeSpectrum.isOpen_basicOpen, (PrimeSpectrum.mem_basicOpen _ _).mpr hg⟩
  exact hgreg y.asIdeal ((PrimeSpectrum.mem_basicOpen _ _).mp hy)

theorem excellentInt_isExcellentRing (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] :
    IsExcellentRing B := by
  exact ⟨Algebra.FiniteType.isNoetherianRing ℤ B, excellentInt_isGRing B,
    excellentInt_isJTwoRing B, excellentInt_isUniversallyCatenaryRing B⟩

private theorem excellentInt_natCast_residueField_eq_zero (R : Type u) [CommRing R]
    (x : Spec (CommRingCat.of R)) (n : ℕ) :
    (n : (Spec (CommRingCat.of R)).residueField x) = 0 ↔
      (n : R) ∈ (x : PrimeSpectrum R).asIdeal := by
  have h1 : (n : (Spec (CommRingCat.of R)).residueField x) =
      (Spec (CommRingCat.of R)).evaluation ⊤ x (by simp)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (n : R)) := by
    rw [map_natCast, map_natCast]
  rw [h1, Scheme.evaluation_eq_zero_iff_notMem_basicOpen, basicOpen_eq_of_affine]
  exact (not_congr (PrimeSpectrum.mem_basicOpen (n : R) x)).trans not_not

theorem nonVacuity_mixed (p₀ d : ℕ) (hd : 1 ≤ d) :
    ∃ X : Scheme.{u}, ExcellentHypotheses d X ∧ ResidueCharacteristicsZeroOrAtLeast p₀ X ∧
      ∃ x x' : X, x' ⤳ x ∧ ringChar (X.residueField x') = 0 ∧
        ringChar (X.residueField x) ≠ 0 := by
  classical
  let eZ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  have : IsDomain (ULift.{u} ℤ) := Function.Injective.isDomain (eZ : ULift.{u} ℤ →+* ℤ) eZ.injective
  have : IsPrincipalIdealRing (ULift.{u} ℤ) :=
    IsPrincipalIdealRing.of_surjective (eZ.symm : ℤ →+* ULift.{u} ℤ) eZ.symm.surjective
  let N : ULift.{u} ℤ := ((p₀.factorial : ℕ) : ULift.{u} ℤ)
  have hN0 : N ≠ 0 := by
    intro h
    have h1 := congrArg eZ h
    rw [map_natCast, map_zero] at h1
    exact Nat.factorial_ne_zero p₀ (by exact_mod_cast h1)
  let R := Localization.Away N
  have hM : Submonoid.powers N ≤ nonZeroDivisors (ULift.{u} ℤ) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hN0
  have : IsDomain R := IsLocalization.isDomain_localization hM
  have : IsDedekindDomain R := IsLocalization.isDedekindDomain (ULift.{u} ℤ) hM R
  have hnat : ∀ n : ℕ, (n : R) = 0 → n = 0 := by
    intro n h
    rw [← map_natCast (algebraMap (ULift.{u} ℤ) R), ← map_zero (algebraMap (ULift.{u} ℤ) R)] at h
    have h1 := congrArg eZ (IsLocalization.injective R hM h)
    rw [map_natCast, map_zero] at h1
    exact_mod_cast h1
  have hunit : IsUnit ((p₀.factorial : ℕ) : R) := by
    rw [← map_natCast (algebraMap (ULift.{u} ℤ) R)]
    exact IsLocalization.Away.algebraMap_isUnit N
  have hft : Algebra.FiniteType ℤ R := by
    have : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
      Algebra.FiniteType.of_surjective (eZ.symm : ℤ →+* ULift.{u} ℤ).toIntAlgHom eZ.symm.surjective
    have : Algebra.FinitePresentation (ULift.{u} ℤ) R := IsLocalization.Away.finitePresentation N
    exact Algebra.FiniteType.trans (S := ULift.{u} ℤ) inferInstance inferInstance
  have hft' : @Algebra.FiniteType ℤ R _ _ (Ring.toIntAlgebra R) := by
    have h : (inferInstance : Algebra ℤ R) = Ring.toIntAlgebra R := Subsingleton.elim _ _
    exact h ▸ hft
  let X := Spec (CommRingCat.of R)
  have hres : ResidueCharacteristicsZeroOrAtLeast p₀ X := by
    intro x
    rcases CharP.char_is_prime_or_zero (X.residueField x) (ringChar (X.residueField x)) with hp | h0
    · right
      by_contra hlt
      have h1 := (excellentInt_natCast_residueField_eq_zero R x _).1 ringChar.Nat.cast_ringChar
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hp.pos (not_le.1 hlt).le
      have h2 : ((p₀.factorial : ℕ) : R) ∈ (x : PrimeSpectrum R).asIdeal := by
        rw [hk, Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ h1
      exact (x : PrimeSpectrum R).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hunit)
    · exact Or.inl h0
  have hexc : IsExcellentScheme X := by
    intro x
    refine ⟨⟨⊤, isAffineOpen_top X⟩, by simp, ?_⟩
    let e : R ≃+* Γ(X, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm
    have : Algebra.FiniteType ℤ Γ(X, ⊤) := by
      let _ : Algebra ℤ R := Ring.toIntAlgebra R
      have := hft'
      exact Algebra.FiniteType.of_surjective (e : R →+* Γ(X, ⊤)).toIntAlgHom e.surjective
    exact excellentInt_isExcellentRing Γ(X, ⊤)
  have hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
    have h1 : topologicalKrullDim X = ringKrullDim R :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R
    have h2 : Ring.KrullDimLE 1 R := by
      refine Ring.krullDimLE_one_iff.2 fun I hI => ?_
      by_cases hI0 : I = ⊥
      · left
        rw [IsDomain.minimalPrimes_eq_singleton_bot, hI0]
        rfl
      · exact Or.inr (hI.isMaximal hI0)
    rw [h1]
    exact (Ring.krullDimLE_iff.1 h2).trans (by exact_mod_cast hd)
  have hred : IsReduced X := inferInstance
  have hcpt : CompactSpace X := (inferInstance : CompactSpace (PrimeSpectrum R))
  refine ⟨X, ⟨hcpt, hred, hexc, hdim⟩, hres, ?_⟩
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (p₀ + 1)
  let P0 : Ideal (ULift.{u} ℤ) := (Ideal.span {(p : ℤ)}).comap (eZ : ULift.{u} ℤ →+* ℤ)
  have hP0 : P0.IsPrime := by
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.mp hp)
    exact Ideal.comap_isPrime _ _
  have hpP0 : (p : ULift.{u} ℤ) ∈ P0 := by
    rw [Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have hNP0 : N ∉ P0 := by
    intro h
    rw [Ideal.mem_comap, map_natCast, Ideal.mem_span_singleton] at h
    have h1 : p ∣ p₀.factorial := by exact_mod_cast h
    rw [hp.dvd_factorial] at h1
    omega
  have hdisj : Disjoint (Submonoid.powers N : Set (ULift.{u} ℤ)) (P0 : Set (ULift.{u} ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hNP0 (hP0.mem_of_pow_mem k hk)
  let Q : Ideal R := P0.map (algebraMap (ULift.{u} ℤ) R)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers N) R P0 hP0 hdisj
  let x : X := (⟨Q, hQ⟩ : PrimeSpectrum R)
  let x' : X := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  refine ⟨x, x', (PrimeSpectrum.le_iff_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
    ⟨Q, hQ⟩).1 bot_le, ?_, ?_⟩
  · rcases CharP.char_is_prime_or_zero (X.residueField x') (ringChar (X.residueField x')) with
      hc | h0
    · exfalso
      have h1 := (excellentInt_natCast_residueField_eq_zero R x' _).1 ringChar.Nat.cast_ringChar
      exact hc.ne_zero (hnat _ ((Ideal.mem_bot).1 h1))
    · exact h0
  · intro h0
    have h1 : (p : X.residueField x) = 0 := by
      rw [excellentInt_natCast_residueField_eq_zero R x p, ← map_natCast (algebraMap (ULift.{u} ℤ) R)]
      exact Ideal.mem_map_of_mem _ hpP0
    rw [ringChar.spec, h0, zero_dvd_iff] at h1
    exact hp.ne_zero h1

end LargeCharacteristic.Mixed

end
