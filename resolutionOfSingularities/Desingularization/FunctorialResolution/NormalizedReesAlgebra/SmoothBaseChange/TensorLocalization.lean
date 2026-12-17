import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.SpansOverBaseChange
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.TensorLocalization
universe u

open TensorProduct Polynomial

section

section

variable {A B P L : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing P] [Algebra A P] [CommRing L]
  [Algebra A L] [Algebra P L] [IsScalarTower A P L]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorLocalizationMap : B ⊗[A] P →ₐ[B] B ⊗[A] L :=
  Algebra.TensorProduct.map (AlgHom.id B B) (IsScalarTower.toAlgHom A P L)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensor_exists_mul_eq_tensorLocalizationMap (M : Submonoid P) [IsLocalization M L] (t : B ⊗[A] L) :
    ∃ s ∈ M, ∃ u : B ⊗[A] P, ((1 : B) ⊗ₜ[A] algebraMap P L s) * t = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorLocalizationMap u := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul b l =>
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective M l
    refine ⟨s, s.2, b ⊗ₜ p, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsLocalization.mk'_spec']
    simp
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁, u₁, e₁⟩ := h₁
    obtain ⟨s₂, hs₂, u₂, e₂⟩ := h₂
    refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, ((1 : B) ⊗ₜ[A] s₂) * u₁ + ((1 : B) ⊗ₜ[A] s₁) * u₂, ?_⟩
    simp only [map_add, map_mul]
    rw [← e₁, ← e₂]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom', map_mul]
    have h : (1 : B) ⊗ₜ[A] (algebraMap P L s₁ * algebraMap P L s₂) =
        ((1 : B) ⊗ₜ[A] algebraMap P L s₁) * ((1 : B) ⊗ₜ[A] algebraMap P L s₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h]
    ring

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.injective_of_comp_tensorLocalizationMap (M : Submonoid P) [IsLocalization M L] {U : Type u} [CommRing U]
    (ψ : B ⊗[A] L →+* U) (h : Function.Injective (ψ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorLocalizationMap (B := B) (A := A) (P := P) (L := L)).toRingHom)) :
    Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, hs, u, e⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensor_exists_mul_eq_tensorLocalizationMap M t
  have hu : u = 0 := by
    apply h
    rw [map_zero, RingHom.comp_apply]
    show ψ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorLocalizationMap u) = 0
    rw [← e, map_mul, ht, mul_zero]
  rw [hu, map_zero] at e
  have hunit : IsUnit ((1 : B) ⊗ₜ[A] algebraMap P L s) :=
    (IsLocalization.map_units L ⟨s, hs⟩).map (Algebra.TensorProduct.includeRight (R := A) (A := B))
  exact hunit.mul_right_eq_zero.1 e

end

section

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.toAddMonoidAlgebraLinearEquiv (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] :
    K[X] ≃ₗ[A] AddMonoidAlgebra K ℕ where
  toFun p := p.toFinsupp
  invFun f := Polynomial.ofFinsupp f
  map_add' p q := Polynomial.toFinsupp_add p q
  map_smul' a p := Polynomial.toFinsupp_smul a p
  left_inv p := by cases p; rfl
  right_inv f := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeffLinearEquiv (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] : K[X] ≃ₗ[A] (ℕ →₀ K) :=
  (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.toAddMonoidAlgebraLinearEquiv A K).trans (AddMonoidAlgebra.coeffLinearEquiv A)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeffLinearEquiv_apply {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (p : K[X]) (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeffLinearEquiv A K p n = p.coeff n := by
  rw [← Polynomial.toFinsupp_apply]; rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensor_polynomial_injective {A B K KB : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing K]
    [Algebra A K] [CommRing KB] (ψ : B ⊗[A] K →+ KB) (hψ : Function.Injective ψ)
    (ρ : B ⊗[A] K[X] →+ KB[X]) (hρ : ∀ (b : B) (f : K[X]) (n : ℕ), (ρ (b ⊗ₜ f)).coeff n = ψ (b ⊗ₜ f.coeff n)) :
    Function.Injective ρ := by
  let T : B ⊗[A] K[X] ≃ₗ[A] (ℕ →₀ B ⊗[A] K) :=
    (TensorProduct.congr (LinearEquiv.refl A B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeffLinearEquiv A K)).trans (TensorProduct.finsuppRight A A B K ℕ)
  have key : ∀ t n, (ρ t).coeff n = ψ (T t n) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => intro n; simp
    | tmul b f =>
      intro n
      rw [hρ]
      simp [T, TensorProduct.finsuppRight_apply_tmul_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeffLinearEquiv_apply]
    | add x y hx hy => intro n; simp [map_add, hx, hy]
  rw [injective_iff_map_eq_zero]
  intro t ht
  apply T.injective
  rw [map_zero]
  ext n
  apply hψ
  rw [← key, ht]
  simp

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.TensorLocalization
