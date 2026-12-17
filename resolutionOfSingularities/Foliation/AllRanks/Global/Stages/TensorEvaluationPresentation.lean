import Foliation.AllRanks.Global.Stages.StandardEtaleStepZigzag

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

section tens

variable {A B A₂ : Type v} [CommRing A] [CommRing B] [Algebra A B] [CommRing A₂] [Algebra A A₂]
  {n : ℕ} (b : Fin n → B)

def evalTensor : MvPolynomial (Fin n) A₂ →+* TensorProduct A B A₂ :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : A₂ →ₐ[A] TensorProduct A B A₂).toRingHom
    (fun j => b j ⊗ₜ[A] (1 : A₂))

theorem evalTensor_C (a : A₂) : evalTensor (A := A) b (C a) = (1 : B) ⊗ₜ[A] a := by
  simp [evalTensor, Algebra.TensorProduct.includeRight_apply]

theorem evalTensor_X (j : Fin n) : evalTensor (A := A) (A₂ := A₂) b (X j) = b j ⊗ₜ[A] (1 : A₂) := by
  simp [evalTensor]

theorem evalTensor_map (p : MvPolynomial (Fin n) A) :
    evalTensor (A := A) (A₂ := A₂) b (MvPolynomial.map (algebraMap A A₂) p) = (MvPolynomial.aeval b p) ⊗ₜ[A] (1 : A₂) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, evalTensor_C, aeval_C, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, TensorProduct.add_tmul]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_X, evalTensor_X, map_mul, aeval_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem aeval_surjective_of_adjoin_eq_top (hgen : Algebra.adjoin A (Set.range b) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := A) b) := by
  intro x
  have hx : x ∈ (⊤ : Subalgebra A B) := Algebra.mem_top
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hx
  exact hx

theorem evalTensor_surjective (hgen : Algebra.adjoin A (Set.range b) = ⊤) :
    Function.Surjective (evalTensor (A := A) (A₂ := A₂) b) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x a =>
    obtain ⟨p, hp⟩ := aeval_surjective_of_adjoin_eq_top b hgen x
    refine ⟨MvPolynomial.map (algebraMap A A₂) p * C a, ?_⟩
    rw [map_mul, evalTensor_map, evalTensor_C, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hp]
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [map_add, hp, hq]⟩

theorem ker_evalTensor (hgen : Algebra.adjoin A (Set.range b) = ⊤) :
    RingHom.ker (evalTensor (A := A) (A₂ := A₂) b) = (presentationKer (A := A) b).map (MvPolynomial.map (algebraMap A A₂)) := by
  set J := (presentationKer (A := A) b).map (MvPolynomial.map (algebraMap A A₂)) with hJ
  apply le_antisymm
  · let φ : MvPolynomial (Fin n) A →ₐ[A] (MvPolynomial (Fin n) A₂ ⧸ J) :=
      MvPolynomial.aeval (fun j => Ideal.Quotient.mk J (X j))
    have hφ : ∀ p, φ p = Ideal.Quotient.mk J (MvPolynomial.map (algebraMap A A₂) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C, map_C]
        rfl
      | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
      | mul_X p j hp => rw [map_mul, hp, aeval_X, map_mul, map_X, map_mul]
    have hφ0 : ∀ p ∈ RingHom.ker (MvPolynomial.aeval (R := A) b), φ p = 0 := by
      intro p hp
      rw [hφ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hp
    let e := Ideal.quotientKerAlgEquivOfSurjective (aeval_surjective_of_adjoin_eq_top b hgen)
    let fB : B →ₐ[A] (MvPolynomial (Fin n) A₂ ⧸ J) :=
      (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := A) b)) φ hφ0).comp e.symm.toAlgHom
    let fA : A₂ →ₐ[A] (MvPolynomial (Fin n) A₂ ⧸ J) := IsScalarTower.toAlgHom A A₂ _
    let ιQ := Algebra.TensorProduct.productMap fB fA
    have hfB : ∀ j, fB (b j) = Ideal.Quotient.mk J (X j) := by
      intro j
      have he : e.symm (b j) = Ideal.Quotient.mk _ (X j) := by
        rw [AlgEquiv.symm_apply_eq]
        show b j = MvPolynomial.aeval b (X j)
        rw [aeval_X]
      show Ideal.Quotient.liftₐ _ φ hφ0 (e.symm (b j)) = _
      rw [he]
      show φ (X j) = _
      rw [hφ, map_X]
    have key : ∀ p, ιQ (evalTensor b p) = Ideal.Quotient.mk J p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [evalTensor_C]
        show fB 1 * fA a = _
        rw [map_one, one_mul]
        rfl
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p j hp =>
        rw [map_mul, map_mul, hp, evalTensor_X, map_mul]
        congr 1
        show fB (b j) * fA 1 = _
        rw [map_one, mul_one, hfB]
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← key, RingHom.mem_ker.mp hp, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have hp' : MvPolynomial.aeval b p = 0 := hp
    rw [Ideal.mem_comap, RingHom.mem_ker, evalTensor_map, hp', TensorProduct.zero_tmul]

end tens

theorem exists_isStandardEtale_localization {R C B₂ : Type v} [CommRing R] [CommRing C] [CommRing B₂] [Algebra R C] [Algebra R B₂]
    [Algebra C B₂] [IsScalarTower R C B₂] [Algebra.Etale R C] [Algebra.Etale R B₂]
    (y : Ideal B₂) [y.IsPrime] : ∃ f ∉ y, Algebra.IsStandardEtale C (Localization.Away f) := by
  haveI : Algebra.Etale C B₂ := Algebra.Etale.of_restrictScalars R C B₂
  haveI : Algebra.FormallyEtale B₂ (Localization.AtPrime y) :=
    Algebra.FormallyEtale.of_isLocalization y.primeCompl
  haveI : Algebra.IsEtaleAt C y := Algebra.FormallyEtale.comp C B₂ (Localization.AtPrime y)
  exact Algebra.IsEtaleAt.exists_isStandardEtale (R := C) y

section gg

variable {A₂ : Type v} [CommRing A₂] {ρ : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {S : Type v} [CommRing S] [Algebra A₂ S] {T : Type u} [CommRing T] (κ : S →+* T)

theorem isBaseChangeMove_localizedPresentationPointedDatum_reindex {m m' : ℕ} (e : Fin m' ≃ Fin m) (v : Fin m → S) (s : MvPolynomial (Fin m) A₂)
    (hu : IsUnit (aeval v s)) (s' : MvPolynomial (Fin m') A₂) (hu' : IsUnit (aeval (v ∘ e) s'))
    (hs : IsUnit (algebraMap _ (Localization.Away s') (rename e.symm s))) :
    IsBaseChangeMove (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu) (localizedPresentationPointedDatum δ₂ cT₂ κ m' (v ∘ e) s' hu') := by
  obtain rfl : m' = m := by simpa using Fintype.card_congr e
  exact isBaseChangeMove_localizedPresentationPointedDatum_perm_away δ₂ cT₂ κ e v s hu s' hu' hs

end gg

end Foliation.AllRanks.Global.Stages

end
