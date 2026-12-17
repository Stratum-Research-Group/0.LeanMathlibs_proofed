import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.LocalizationsOfSmoothAlgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.EtalePresentations
open TensorProduct IsLocalRing

universe u

section

section
variable {T S B C : Type u} [CommRing T] [CommRing S] [CommRing B] [CommRing C] [Algebra T S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.tensor_tmul_one_eq (θ : T →+* B) (hθ : Function.Surjective θ) :
    letI : Algebra T B := θ.toAlgebra
    ∀ w : B ⊗[T] S, ∃ s : S, w = (1 : B) ⊗ₜ s := by
  letI : Algebra T B := θ.toAlgebra
  intro w
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [tmul_zero]⟩
  | tmul b s =>
    obtain ⟨t, rfl⟩ := hθ b
    refine ⟨t • s, ?_⟩
    have : θ t = t • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this, smul_tmul]
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', rfl⟩ := hy
    exact ⟨s + s', by rw [tmul_add]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.tensor_tmul_eq_zero (θ : T →+* B) :
    letI : Algebra T B := θ.toAlgebra
    ∀ s ∈ Ideal.map (algebraMap T S) (RingHom.ker θ), (1 : B) ⊗ₜ[T] s = 0 := by
  letI : Algebra T B := θ.toAlgebra
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    have h1 : algebraMap T S t = t • (1 : S) := Algebra.algebraMap_eq_smul_one t
    rw [h1, ← smul_tmul]
    have : t • (1 : B) = θ t := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this, RingHom.mem_ker.1 ht, zero_tmul]
  | zero => rw [tmul_zero]
  | add x y _ _ hx hy => rw [tmul_add, hx, hy, add_zero]
  | smul a x _ hx =>
    have : (1 : B) ⊗ₜ[T] (a • x) = ((1 : B) ⊗ₜ[T] a) * ((1 : B) ⊗ₜ[T] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
    rw [this, hx, mul_zero]

end

section
variable {T S B C : Type u} [CommRing T] [CommRing S] [CommRing B] [CommRing C] [Algebra T S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.isIntegrallyClosed_of_etale_presentation [IsDomain B] [IsIntegrallyClosed B] [Algebra.Etale T S] [IsLocalRing C]
    (θ : T →+* B) (hθ : Function.Surjective θ) (ψ : S →+* C) (θ' : B →+* C)
    (hcomp : θ'.comp θ = ψ.comp (algebraMap T S))
    (hsurj : ∀ z : C, ∃ a b : S, IsUnit (ψ b) ∧ z * ψ b = ψ a)
    (hker : ∀ s : S, ψ s = 0 → ∃ b : S, IsUnit (ψ b) ∧ b * s ∈ Ideal.map (algebraMap T S) (RingHom.ker θ)) :
    IsDomain C ∧ IsIntegrallyClosed C := by
  letI : Algebra T B := θ.toAlgebra
  letI : Algebra T C := (ψ.comp (algebraMap T S)).toAlgebra
  let f : B →ₐ[T] C := { toRingHom := θ', commutes' := fun t => RingHom.congr_fun hcomp t }
  let g : S →ₐ[T] C := { toRingHom := ψ, commutes' := fun t => rfl }
  let Λ : B ⊗[T] S →ₐ[T] C := Algebra.TensorProduct.productMap f g
  have hΛ : ∀ s : S, Λ ((1 : B) ⊗ₜ s) = ψ s := by
    intro s
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  letI : Algebra (B ⊗[T] S) C := Λ.toRingHom.toAlgebra
  let z : Ideal (B ⊗[T] S) := (maximalIdeal C).comap Λ.toRingHom
  haveI : z.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ s : S, IsUnit (ψ s) → (1 : B) ⊗ₜ[T] s ∈ z.primeCompl := by
    intro s hs
    show Λ.toRingHom _ ∉ maximalIdeal C
    change Λ _ ∉ maximalIdeal C
    rw [hΛ]; exact IsLocalRing.notMem_maximalIdeal.2 hs
  have hloc : IsLocalization z.primeCompl C := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact IsLocalRing.notMem_maximalIdeal.1 hy
    · intro c
      obtain ⟨a, b, hb, hab⟩ := hsurj c
      refine ⟨⟨(1 : B) ⊗ₜ a, ⟨(1 : B) ⊗ₜ b, hmem b hb⟩⟩, ?_⟩
      change c * Λ _ = Λ _
      rw [hΛ, hΛ]; exact hab
    · intro x y hxy
      change Λ x = Λ y at hxy
      obtain ⟨s, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.tensor_tmul_one_eq θ hθ (x - y)
      have h0 : ψ s = 0 := by rw [← hΛ, ← hs, map_sub]; exact sub_eq_zero.2 hxy
      obtain ⟨b, hb, hbs⟩ := hker s h0
      refine ⟨⟨(1 : B) ⊗ₜ b, hmem b hb⟩, ?_⟩
      change (1 : B) ⊗ₜ b * x = (1 : B) ⊗ₜ b * y
      rw [← sub_eq_zero, ← mul_sub, hs, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.tensor_tmul_eq_zero θ _ hbs
  obtain ⟨hd, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalityUnderSmoothMaps.isIntegrallyClosed_localization_of_etale (P := B) (E := B ⊗[T] S) z
  let eqv := IsLocalization.algEquiv z.primeCompl (Localization.AtPrime z) C
  exact ⟨eqv.toMulEquiv.symm.isDomain, IsIntegrallyClosed.of_equiv eqv.toRingEquiv⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.EtalePresentations
