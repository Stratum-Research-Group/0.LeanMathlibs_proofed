import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TaylorPartialDeriv
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {M : Type*} [AddCommGroup M] [Module K M] [Module k M] [IsScalarTower k K M]

theorem derivation_aeval_eq_derivative_smul (δ : Derivation k K M) (F0 : IntermediateField k K) (h0 : ∀ x ∈ F0, δ x = 0)
    (α : K) (p : F0[X]) : δ (aeval α p) = aeval α (derivative p) • δ α := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
      h0 (algebraMap F0 K a) (by rw [IntermediateField.algebraMap_apply]; exact a.2), smul_zero,
      add_zero, Derivation.leibniz_pow]
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul]
    congr 1

theorem derivation_eq_zero_of_isSeparable (δ : Derivation k K M) {n : ℕ} (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (hτ : ∀ i, δ (τ i) = 0) (g : K) : δ g = 0 := by
  let Z : IntermediateField k K :=
    { carrier := {x | δ x = 0}
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a * b) = 0 by
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a + b) = 0 by
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => show δ (algebraMap k K c) = 0 from δ.map_algebraMap c
      inv_mem' := fun x (hx : δ x = 0) => show δ x⁻¹ = 0 by
        by_cases hx0 : x = 0
        · simp [hx0]
        have h1 := δ.leibniz x x⁻¹
        rw [mul_inv_cancel₀ hx0, δ.map_one_eq_zero, hx, smul_zero, add_zero] at h1
        have := congrArg (fun m => x⁻¹ • m) h1.symm
        simpa [smul_smul, inv_mul_cancel₀ hx0] using this }
  have hle : IntermediateField.adjoin k (Set.range τ) ≤ Z :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hτ i)
  have h0 : ∀ x ∈ IntermediateField.adjoin k (Set.range τ), δ x = 0 := fun x hx => hle hx
  have key := derivation_aeval_eq_derivative_smul δ _ h0 g (minpoly (IntermediateField.adjoin k (Set.range τ)) g)
  rw [minpoly.aeval, map_zero] at key
  have hd := (hsep g).aeval_derivative_ne_zero (minpoly.aeval _ g)
  exact (smul_eq_zero.1 key.symm).resolve_left hd

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem kaehlerD_eq_sum_taylorPartialDeriv_smul (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) {τ : Fin n → K}
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g) (g : K) :
    KaehlerDifferential.D k K g = ∑ j, taylorPartialDeriv T j g • KaehlerDifferential.D k K (τ j) := by
  let L : K →ₗ[k] Ω[K⁄k] :=
    { toFun := fun g => KaehlerDifferential.D k K g - ∑ j, taylorPartialDeriv T j g • KaehlerDifferential.D k K (τ j)
      map_add' := fun x y => by simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        simp only [map_smul, Derivation.map_smul, RingHom.id_apply, smul_sub, Finset.smul_sum,
          smul_assoc] }
  let δ : Derivation k K Ω[K⁄k] := Derivation.mk' L (fun a b => by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, taylorPartialDeriv_mul hTc, add_smul,
      Finset.sum_add_distrib, smul_sub, Finset.smul_sum, smul_smul, mul_comm]
    abel)
  have hz := derivation_eq_zero_of_isSeparable δ τ hsep (fun i => by
    show L (τ i) = 0
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, taylorPartialDeriv_basis_eq_ite hτ]
    simp [ite_smul])
  exact sub_eq_zero.1 (hz g)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}

noncomputable def differentialCorrection (C : Subalgebra k K) (hτC : ∀ j, τ j ∈ C) (x : C)
    (hx : ∀ j, taylorPartialDeriv T j x ∈ C) : Ω[C⁄k] :=
  KaehlerDifferential.D k C x - ∑ j, (⟨taylorPartialDeriv T j x, hx j⟩ : C) • KaehlerDifferential.D k C ⟨τ j, hτC j⟩

theorem map_differentialCorrection_field_eq_zero (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (C : Subalgebra k K) (hτC : ∀ j, τ j ∈ C) (x : C) (hx : ∀ j, taylorPartialDeriv T j x ∈ C) :
    KaehlerDifferential.map k k C K (differentialCorrection (T := T) C hτC x hx) = 0 := by
  rw [differentialCorrection, map_sub, map_sum, KaehlerDifferential.map_D]
  rw [sub_eq_zero, kaehlerD_eq_sum_taylorPartialDeriv_smul hTc hτ hsep]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearMap.map_smul, KaehlerDifferential.map_D]
  exact (algebraMap_smul K (⟨taylorPartialDeriv T j x, hx j⟩ : C) (KaehlerDifferential.D k K (τ j) : Ω[K⁄k])).symm

theorem map_differentialCorrection_of_le (B C : Subalgebra k K) (hBC : B ≤ C) (hτB : ∀ j, τ j ∈ B) (x : B)
    (hx : ∀ j, taylorPartialDeriv T j x ∈ B) :
    letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
    haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    KaehlerDifferential.map k k B C (differentialCorrection (T := T) B hτB x hx) =
      differentialCorrection (T := T) C (fun j => hBC (hτB j)) (Subalgebra.inclusion hBC x)
        (fun j => hBC (hx j)) := by
  letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [differentialCorrection, differentialCorrection, map_sub, map_sum, KaehlerDifferential.map_D]
  simp only [map_smul, KaehlerDifferential.map_D]
  rfl

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
