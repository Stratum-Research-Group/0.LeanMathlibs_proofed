import LargeCharacteristic.Excellent.GRingTransport
import LargeCharacteristic.Foundations.CompletionQuotient

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

open IsLocalRing

section Surjective

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

theorem gRingStable_tensor_ringEquiv (f : A →+* B) (hf : Function.Surjective f)
    (E : (AdicCompletion (maximalIdeal A) A ⧸
        (RingHom.ker f).map (algebraMap A (AdicCompletion (maximalIdeal A) A))) ≃+*
      AdicCompletion (maximalIdeal B) B)
    (hE : ∀ a : A, E (Ideal.Quotient.mk _ (algebraMap A (AdicCompletion (maximalIdeal A) A) a)) =
      algebraMap B (AdicCompletion (maximalIdeal B) B) (f a))
    (L : Type u) [CommRing L] [Algebra B L] :
    letI : Algebra A L := ((algebraMap B L).comp f).toAlgebra
    Nonempty (TensorProduct A (AdicCompletion (maximalIdeal A) A) L ≃+*
      TensorProduct B (AdicCompletion (maximalIdeal B) B) L) := by
  let algAL : Algebra A L := ((algebraMap B L).comp f).toAlgebra
  set Ac := AdicCompletion (maximalIdeal A) A
  set Bc := AdicCompletion (maximalIdeal B) B
  set U := TensorProduct A Ac L
  set T := TensorProduct B Bc L

  let algAT : Algebra A T := ((algebraMap B T).comp f).toAlgebra
  let Ψ1 : Ac →ₐ[A] T :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp
        (E.toRingHom.comp (Ideal.Quotient.mk _))
      commutes' := fun a => by
        show E (Ideal.Quotient.mk _ (algebraMap A Ac a)) ⊗ₜ[B] (1 : L) = algebraMap B T (f a)
        rw [hE, Algebra.TensorProduct.algebraMap_apply] }
  let Ψ2 : L →ₐ[A] T :=
    { toRingHom := (Algebra.TensorProduct.includeRight : L →ₐ[B] T).toRingHom
      commutes' := fun a => (Algebra.TensorProduct.includeRight : L →ₐ[B] T).commutes (f a) }
  let Ψ : U →ₐ[A] T := Algebra.TensorProduct.lift Ψ1 Ψ2 fun _ _ => Commute.all _ _
  have hΨ : ∀ (x : Ac) (l : L), Ψ (x ⊗ₜ[A] l) = E (Ideal.Quotient.mk _ x) ⊗ₜ[B] l := by
    intro x l
    rw [Algebra.TensorProduct.lift_tmul]
    show (E (Ideal.Quotient.mk _ x) ⊗ₜ[B] (1 : L)) * ((1 : Bc) ⊗ₜ[B] l) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

  have key0 : ∀ a ∈ RingHom.ker f, algebraMap A U a = 0 := by
    intro a ha
    rw [Algebra.TensorProduct.algebraMap_apply']
    show (1 : Ac) ⊗ₜ[A] algebraMap B L (f a) = 0
    rw [RingHom.mem_ker.1 ha, map_zero, TensorProduct.tmul_zero]
  let g : B →+* U := (Ideal.Quotient.lift (RingHom.ker f) (algebraMap A U) key0).comp
    (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
  have hg : ∀ a : A, g (f a) = algebraMap A U a := by
    intro a
    have h1 : (RingHom.quotientKerEquivOfSurjective hf).symm (f a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
    show Ideal.Quotient.lift _ _ key0 ((RingHom.quotientKerEquivOfSurjective hf).symm (f a)) = _
    rw [h1, Ideal.Quotient.lift_mk]
  let algBU : Algebra B U := g.toAlgebra
  have hι : ∀ z ∈ (RingHom.ker f).map (algebraMap A Ac),
      (Algebra.TensorProduct.includeLeftRingHom : Ac →+* U) z = 0 := by
    have hle : (RingHom.ker f).map (algebraMap A Ac) ≤
        RingHom.ker (Algebra.TensorProduct.includeLeftRingHom : Ac →+* U) := by
      refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, Algebra.TensorProduct.includeLeftRingHom_apply,
        ← Algebra.TensorProduct.algebraMap_apply]
      exact key0 a ha
    exact fun z hz => RingHom.mem_ker.1 (hle hz)
  let ι : (Ac ⧸ (RingHom.ker f).map (algebraMap A Ac)) →+* U := Ideal.Quotient.lift _ _ hι
  have hιmk : ∀ x : Ac, ι (Ideal.Quotient.mk _ x) = x ⊗ₜ[A] (1 : L) := fun x => by
    simp only [ι, Ideal.Quotient.lift_mk]
    rfl
  let Φ1 : Bc →ₐ[B] U :=
    { toRingHom := ι.comp E.symm.toRingHom
      commutes' := fun b => by
        obtain ⟨a, rfl⟩ := hf b
        show ι (E.symm (algebraMap B Bc (f a))) = g (f a)
        rw [← hE, RingEquiv.symm_apply_apply, hιmk, hg, Algebra.TensorProduct.algebraMap_apply] }
  let Φ2 : L →ₐ[B] U :=
    { toRingHom := (Algebra.TensorProduct.includeRight : L →ₐ[A] U).toRingHom
      commutes' := fun b => by
        obtain ⟨a, rfl⟩ := hf b
        show (Algebra.TensorProduct.includeRight : L →ₐ[A] U) (algebraMap A L a) = g (f a)
        rw [hg]
        exact (Algebra.TensorProduct.includeRight : L →ₐ[A] U).commutes a }
  let Φ : T →ₐ[B] U := Algebra.TensorProduct.lift Φ1 Φ2 fun _ _ => Commute.all _ _
  have hΦ : ∀ (x : Ac) (l : L), Φ (E (Ideal.Quotient.mk _ x) ⊗ₜ[B] l) = x ⊗ₜ[A] l := by
    intro x l
    rw [Algebra.TensorProduct.lift_tmul]
    show ι (E.symm (E (Ideal.Quotient.mk _ x))) * ((1 : Ac) ⊗ₜ[A] l) = _
    rw [RingEquiv.symm_apply_apply, hιmk, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hleft : Function.LeftInverse Φ Ψ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x l => rw [hΨ, hΦ]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse Φ Ψ := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y l =>
      obtain ⟨q, rfl⟩ := E.surjective y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hΦ, hΨ]
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  exact ⟨RingEquiv.ofBijective (Ψ : U →+* T) ⟨hleft.injective, hright.surjective⟩⟩

theorem gRingStable_condition_of_surjective [IsNoetherianRing A] (f : A →+* B)
    (hf : Function.Surjective f) (h : GRingTransportCondition A) : GRingTransportCondition B := by
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv f hf (maximalIdeal A) (maximalIdeal B)
    (map_maximalIdeal_of_surjective f hf)
  intro P _ L _ _ _ _ _
  let algAL : Algebra A L := ((algebraMap B L).comp f).toAlgebra
  let κm : (P.comap f).ResidueField →+* P.ResidueField := Ideal.ResidueField.map (P.comap f) P f rfl
  have κsurj : Function.Surjective κm :=
    (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
      (RingHom.surjectiveOnStalks_of_surjective hf) (P.comap f) P rfl).2
  let algKL : Algebra (P.comap f).ResidueField L :=
    ((algebraMap P.ResidueField L).comp κm).toAlgebra
  have : IsScalarTower A (P.comap f).ResidueField L := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap B L (f a) = algebraMap P.ResidueField L (κm (algebraMap A _ a))
    rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply B P.ResidueField L]
  let algKK : Algebra (P.comap f).ResidueField P.ResidueField := κm.toAlgebra
  have : IsScalarTower (P.comap f).ResidueField P.ResidueField L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (P.comap f).ResidueField P.ResidueField :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) κsurj
  have : FiniteDimensional (P.comap f).ResidueField L := Module.Finite.trans P.ResidueField L
  have := h (P.comap f) L
  obtain ⟨e⟩ := gRingStable_tensor_ringEquiv f hf E hE L
  exact IsRegularRing.of_ringEquiv e

end Surjective

theorem gRingStable_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsGRing R) : IsGRing S := by
  rw [isGRing_iff_gRingTransportCondition] at h ⊢
  intro x _
  exact gRingTransport_condition_ringEquiv (Localization.localRingEquiv (x.comap e) x e rfl)
    (h (x.comap e))

theorem gRingStable_quotient {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (h : IsGRing R) : IsGRing (R ⧸ I) := by
  rw [isGRing_iff_gRingTransportCondition] at h ⊢
  intro x _
  have hf := RingHom.surjectiveOnStalks_of_surjective (Ideal.Quotient.mk_surjective (I := I)) x ‹_›
  exact gRingStable_condition_of_surjective _ hf (h (x.comap (Ideal.Quotient.mk I)))

theorem gRingStable_localization {R : Type u} [CommRing R] [IsNoetherianRing R] (M : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (h : IsGRing R) : IsGRing S := by
  rw [isGRing_iff_gRingTransportCondition] at h ⊢
  intro x _
  have : IsLocalization.AtPrime (Localization.AtPrime x) (x.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
      (T := Localization.AtPrime x) x
  exact gRingTransport_condition_ringEquiv
    (IsLocalization.algEquiv (x.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (x.comap (algebraMap R S))) (Localization.AtPrime x)).toRingEquiv
    (h (x.comap (algebraMap R S)))

end Excellent

end LargeCharacteristic

end
