import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing TensorProduct

theorem exists_eq_one_tmul_of_surjective {A B E' : Type*} [CommRing A] [CommRing B] [CommRing E'] [Algebra A B] [Algebra A E']
    (hAB : Function.Surjective (algebraMap A B)) (z : B ⊗[A] E') : ∃ e : E', z = (1 : B) ⊗ₜ[A] e := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b e =>
    obtain ⟨a, rfl⟩ := hAB b
    refine ⟨a • e, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨e1, rfl⟩ := hx
    obtain ⟨e2, rfl⟩ := hy
    exact ⟨e1 + e2, by rw [TensorProduct.tmul_add]⟩

theorem essentiallyEtale_quotient_of_surjective {A B S T : Type u} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
    [Algebra A B] [Algebra A S] [Algebra B T] [IsLocalRing T]
    (hAB : Function.Surjective (algebraMap A B)) (hS : Algebra.EssentiallyEtale A S)
    (f : S →+* T) (hf : Function.Surjective f)
    (hc : ∀ a, f (algebraMap A S a) = algebraMap B T (algebraMap A B a))
    (hker : ∀ s, f s = 0 → ∃ a : A, algebraMap A B a = 0 ∧ ∃ s', s = algebraMap A S a * s') :
    Algebra.EssentiallyEtale B T := by
  classical
  obtain ⟨E', _, _, het, q, hq, ⟨eqv⟩⟩ := hS
  let Lq := Localization.AtPrime q
  let ι : E' →+* S := eqv.toRingHom.comp (algebraMap E' Lq)
  let ψ : E' →+* T := f.comp ι
  have hψA : ∀ a : A, ψ (algebraMap A E' a) = algebraMap B T (algebraMap A B a) := fun a => by
    rw [← hc]
    simp only [ψ, ι, RingHom.comp_apply]
    congr 1
    rw [← IsScalarTower.algebraMap_apply]
    exact eqv.commutes a
  letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψA : E' →ₐ[A] T := { ψ with commutes' := hψA }
  let E'' := B ⊗[A] E'
  let Ψ : E'' →ₐ[B] T := Algebra.TensorProduct.lift (Algebra.ofId B T) ψA (fun _ _ => Commute.all _ _)
  have hΨ : ∀ e, Ψ ((1 : B) ⊗ₜ[A] e) = ψ e := fun e => by
    show Algebra.TensorProduct.lift (Algebra.ofId B T) ψA _ ((1 : B) ⊗ₜ[A] e) = ψ e
    rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]; rfl
  let q'' : Ideal E'' := Ideal.comap Ψ (maximalIdeal T)
  haveI hq'' : q''.IsPrime := Ideal.comap_isPrime _ _
  letI : Algebra E'' T := Ψ.toRingHom.toAlgebra
  haveI : IsScalarTower B E'' T := IsScalarTower.of_algebraMap_eq fun b => (Ψ.commutes b).symm
  have hunit : ∀ s : q.primeCompl, IsUnit (ψ s) := fun s =>
    ((IsLocalization.map_units Lq s).map eqv.toRingHom).map f
  haveI hloc : IsLocalization.AtPrime T q'' := by
    refine ⟨fun t => ?_, fun y => ?_, fun {z1 z2} h => ?_⟩
    · have ht : Ψ t ∉ maximalIdeal T := t.2
      exact (IsLocalRing.notMem_maximalIdeal.1 ht)
    · obtain ⟨x, rfl⟩ := hf y
      obtain ⟨⟨e, s⟩, hes⟩ := IsLocalization.mk'_surjective q.primeCompl (eqv.symm x)
      have hs : Ψ ((1 : B) ⊗ₜ[A] (s : E')) ∉ maximalIdeal T := by
        rw [hΨ]; exact IsLocalRing.notMem_maximalIdeal.2 (hunit s)
      refine ⟨((1 : B) ⊗ₜ[A] e, ⟨(1 : B) ⊗ₜ[A] (s : E'), hs⟩), ?_⟩
      show f x * Ψ ((1 : B) ⊗ₜ[A] (s : E')) = Ψ ((1 : B) ⊗ₜ[A] e)
      rw [hΨ, hΨ]
      simp only [ψ, ι, RingHom.comp_apply]
      rw [← _root_.map_mul]
      congr 1
      have h2 : eqv.symm x * algebraMap E' Lq s = algebraMap E' Lq e := by
        rw [← hes]; exact IsLocalization.mk'_spec _ _ _
      have h3 := congrArg eqv h2
      rw [_root_.map_mul, AlgEquiv.apply_symm_apply] at h3
      exact h3
    · obtain ⟨e1, rfl⟩ := exists_eq_one_tmul_of_surjective hAB z1
      obtain ⟨e2, rfl⟩ := exists_eq_one_tmul_of_surjective hAB z2
      have h' : Ψ ((1 : B) ⊗ₜ[A] e1) = Ψ ((1 : B) ⊗ₜ[A] e2) := h
      rw [hΨ, hΨ] at h'
      have h0 : f (ι (e1 - e2)) = 0 := by
        have : ψ (e1 - e2) = 0 := by rw [map_sub, h', sub_self]
        exact this
      obtain ⟨a, ha0, s', hs'⟩ := hker _ h0
      obtain ⟨⟨e3, s3⟩, h3⟩ := IsLocalization.mk'_surjective q.primeCompl (eqv.symm s')
      have h4 : algebraMap E' Lq ((e1 - e2) * s3) = algebraMap E' Lq (algebraMap A E' a * e3) := by
        have h5 := congrArg eqv.symm hs'
        have e6 : eqv.symm (ι (e1 - e2)) = algebraMap E' Lq (e1 - e2) := eqv.symm_apply_apply _
        have e7 : eqv.symm (algebraMap A S a) = algebraMap E' Lq (algebraMap A E' a) := by
          rw [AlgEquiv.commutes]; exact IsScalarTower.algebraMap_apply A E' Lq a
        rw [_root_.map_mul, e6, e7, ← h3] at h5
        rw [_root_.map_mul, h5, _root_.map_mul, mul_assoc, IsLocalization.mk'_spec]
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl Lq).1 h4
      have hcu : Ψ ((1 : B) ⊗ₜ[A] ((c : E') * s3)) ∉ maximalIdeal T := by
        rw [hΨ]; exact IsLocalRing.notMem_maximalIdeal.2 (hunit (c * s3))
      refine ⟨⟨(1 : B) ⊗ₜ[A] ((c : E') * s3), hcu⟩, ?_⟩
      show ((1 : B) ⊗ₜ[A] ((c : E') * s3)) * ((1 : B) ⊗ₜ[A] e1) =
        ((1 : B) ⊗ₜ[A] ((c : E') * s3)) * ((1 : B) ⊗ₜ[A] e2)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← sub_eq_zero,
        ← TensorProduct.tmul_sub]
      have e8 : (c : E') * s3 * e1 - c * s3 * e2 = a • ((c : E') * e3) := by
        rw [_root_.Algebra.smul_def]; linear_combination hc
      rw [e8, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, ha0, TensorProduct.zero_tmul]
  refine ⟨E'', inferInstance, inferInstance, inferInstance, q'', hq'', ⟨?_⟩⟩
  exact (IsLocalization.algEquiv q''.primeCompl (Localization.AtPrime q'') T).restrictScalars B

end Foliation.AllRanks.Local.Slicing
