import Mathlib

open TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem toIntegralClosure_mem_range {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing B]
    [Algebra R B] (hB : ∀ b : B, IsIntegral R b → ∃ r, algebraMap R B r = b)
    (w : S ⊗[R] integralClosure R B) :
    ∃ s : S, (TensorProduct.toIntegralClosure R S B w : S ⊗[R] B) = algebraMap S (S ⊗[R] B) s := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul s k =>
    obtain ⟨r, hr⟩ := hB k.1 k.2
    refine ⟨r • s, ?_⟩
    change s ⊗ₜ[R] k.1 = _
    rw [← hr, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, Subalgebra.coe_add, ha, hb, map_add]⟩

theorem exists_algebraMap_eq_of_isIntegral_tensorProduct {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing B]
    [Algebra R B] (hB : ∀ b : B, IsIntegral R b → ∃ r, algebraMap R B r = b)
    (H : Function.Bijective (TensorProduct.toIntegralClosure R S B)) (z : S ⊗[R] B) (hz : IsIntegral S z) :
    ∃ s : S, algebraMap S (S ⊗[R] B) s = z := by
  obtain ⟨w, hw⟩ := H.2 ⟨z, hz⟩
  obtain ⟨s, hs⟩ := toIntegralClosure_mem_range hB w
  exact ⟨s, by rw [← hs, hw]⟩

theorem exists_idempotent_of_artinian {E : Type*} [CommRing E] [IsArtinianRing E] [IsReduced E] (z : E) :
    ∃ e : E, IsIdempotentElem e ∧ e * z = z ∧ ∃ y, z * y = e := by
  have : IsSemisimpleRing E := IsArtinianRing.isSemisimpleRing_of_isReduced E
  obtain ⟨J, hJ⟩ := exists_isCompl (Ideal.span {z})
  have h1 : (1 : E) ∈ Ideal.span {z} ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  have hdis : ∀ x, x ∈ Ideal.span {z} → x ∈ J → x = 0 := fun x hx hx' => by
    have := hJ.inf_eq_bot ▸ (Submodule.mem_inf.2 ⟨hx, hx'⟩)
    exact (Submodule.mem_bot E).1 this
  have hab0 : a * b = 0 := hdis _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨a, ?_, ?_, ⟨y, by rw [mul_comm]; exact hy⟩⟩
  · change a * a = a
    have : a * (a + b) = a := by rw [hab, mul_one]
    rwa [mul_add, hab0, add_zero] at this
  · have hzb : z * b = 0 := hdis _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z))
      (Ideal.mul_mem_left _ _ hb)
    have : z * (a + b) = z := by rw [hab, mul_one]
    rw [mul_add, hzb, add_zero] at this
    rw [mul_comm]; exact this

theorem isIdempotentElem_eq_zero_or_one_of_isLocalRing {D : Type*} [CommRing D] [IsLocalRing D] {e : D} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · right
    exact h.mul_left_cancel (by rw [he.eq, mul_one])
  · left
    have : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    exact (h.mul_right_eq_zero).1 this

theorem etale_localization_normal {A C : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing C]
    [Algebra A C] [Algebra.Etale A C] (P : Ideal C) [P.IsPrime] (D : Type u) [CommRing D] [Algebra C D]
    [IsLocalization.AtPrime D P] : IsDomain D ∧ IsIntegrallyClosed D := by
  have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D P
  have : Module.Flat C D := IsLocalization.flat D P.primeCompl

  have hK : ∀ k : FractionRing A, IsIntegral A k → ∃ a, algebraMap A (FractionRing A) a = k :=
    fun k hk => IsIntegrallyClosed.isIntegral_iff.1 hk
  have hF : ∀ f : C ⊗[A] FractionRing A, IsIntegral C f → ∃ c, algebraMap C (C ⊗[A] FractionRing A) c = f :=
    fun f hf => Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.exists_algebraMap_eq_of_isIntegral_tensorProduct hK
      (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := C) (B := FractionRing A)) f hf
  have hE : ∀ z : D ⊗[C] (C ⊗[A] FractionRing A), IsIntegral D z →
      ∃ d, algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)) d = z := fun z hz =>
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.exists_algebraMap_eq_of_isIntegral_tensorProduct hF (TensorProduct.toIntegralClosure_bijective_of_isLocalization (R := C) (S := D)
      (B := C ⊗[A] FractionRing A) P.primeCompl) z hz

  have hCF : Function.Injective (algebraMap C (C ⊗[A] FractionRing A)) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := C) (Algebra.linearMap A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))
    have key : ∀ x : C, (Algebra.linearMap A (FractionRing A)).lTensor C ((TensorProduct.rid A C).symm x) =
        algebraMap C (C ⊗[A] FractionRing A) x := fun x => by
      rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; rfl
    intro x y hxy
    apply (TensorProduct.rid A C).symm.injective
    apply h
    rw [key, key]; exact hxy
  have hDE : Function.Injective (algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A))) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := D)
      (Algebra.linearMap C (C ⊗[A] FractionRing A)) hCF
    have key : ∀ x : D, (Algebra.linearMap C (C ⊗[A] FractionRing A)).lTensor D ((TensorProduct.rid C D).symm x) =
        algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)) x := fun x => by
      rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; rfl
    intro x y hxy
    apply (TensorProduct.rid C D).symm.injective
    apply h
    rw [key, key]; exact hxy

  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] C) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing A) _
  have : IsArtinianRing (FractionRing A ⊗[A] C) := isArtinian_of_tower (FractionRing A) inferInstance
  have : IsReduced (FractionRing A ⊗[A] C) := Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) _
  let eF : C ⊗[A] FractionRing A ≃ₐ[A] FractionRing A ⊗[A] C := Algebra.TensorProduct.comm A C (FractionRing A)
  have : IsArtinianRing (C ⊗[A] FractionRing A) :=
    Function.Surjective.isArtinianRing (f := eF.symm.toRingEquiv.toRingHom) eF.symm.surjective
  have : IsReduced (C ⊗[A] FractionRing A) := isReduced_of_injective eF.toRingEquiv.toRingHom eF.injective
  have : IsArtinianRing ((C ⊗[A] FractionRing A) ⊗[C] D) :=
    IsArtinianRing.localization_artinian (Algebra.algebraMapSubmonoid (C ⊗[A] FractionRing A) P.primeCompl) _
  have : IsReduced ((C ⊗[A] FractionRing A) ⊗[C] D) := by
    let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid (C ⊗[A] FractionRing A) P.primeCompl)
      (Localization (Algebra.algebraMapSubmonoid (C ⊗[A] FractionRing A) P.primeCompl))
      ((C ⊗[A] FractionRing A) ⊗[C] D)
    exact isReduced_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective
  let eE : D ⊗[C] (C ⊗[A] FractionRing A) ≃ₐ[C] (C ⊗[A] FractionRing A) ⊗[C] D :=
    Algebra.TensorProduct.comm C D (C ⊗[A] FractionRing A)
  have : IsArtinianRing (D ⊗[C] (C ⊗[A] FractionRing A)) :=
    Function.Surjective.isArtinianRing (f := eE.symm.toRingEquiv.toRingHom) eE.symm.surjective
  have : IsReduced (D ⊗[C] (C ⊗[A] FractionRing A)) := isReduced_of_injective eE.toRingEquiv.toRingHom eE.injective

  have hidem : ∀ e : D ⊗[C] (C ⊗[A] FractionRing A), IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    have hint : IsIntegral D e := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_two, he.eq, sub_self]
    obtain ⟨d, rfl⟩ := hE e hint
    have hd : IsIdempotentElem d := hDE (by rw [map_mul]; exact he.eq)
    rcases Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isIdempotentElem_eq_zero_or_one_of_isLocalRing hd with h | h
    · left; rw [h, map_zero]
    · right; rw [h, map_one]
  have hunit : ∀ x : D, x ≠ 0 → IsUnit (algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)) x) := by
    intro x hx
    obtain ⟨e, he, hez, y, hy⟩ := exists_idempotent_of_artinian (algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)) x)
    rcases hidem e he with h | h
    · rw [h, zero_mul] at hez
      exact absurd (hDE (hez.symm.trans (map_zero _).symm)) hx
    · rw [h] at hy
      exact isUnit_iff_exists_inv.2 ⟨y, hy⟩
  have hdom : IsDomain D := by
    refine @NoZeroDivisors.to_isDomain D _ _ ⟨fun {x y} hxy => ?_⟩
    by_contra h
    push Not at h
    have := (hunit x h.1).mul_right_eq_zero.1 (by rw [← map_mul, hxy, map_zero])
    exact h.2 (hDE (this.trans (map_zero _).symm))
  refine ⟨hdom, (isIntegrallyClosed_iff (FractionRing D)).2 fun {x} hx => ?_⟩
  let g : FractionRing D →+* D ⊗[C] (C ⊗[A] FractionRing A) :=
    IsLocalization.lift (M := nonZeroDivisors D) (g := algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)))
      (fun y => hunit y.1 (nonZeroDivisors.ne_zero y.2))
  have hg : g.comp (algebraMap D (FractionRing D)) = algebraMap D (D ⊗[C] (C ⊗[A] FractionRing A)) :=
    IsLocalization.lift_comp _
  have hgx : IsIntegral D (g x) :=
    IsIntegral.map_of_comp_eq (RingHom.id D) g (by rw [hg]; rfl) hx
  obtain ⟨d, hd⟩ := hE _ hgx
  have : Nontrivial (D ⊗[C] (C ⊗[A] FractionRing A)) := hDE.nontrivial
  refine ⟨d, g.injective ?_⟩
  rw [← RingHom.comp_apply, hg]
  exact hd

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
