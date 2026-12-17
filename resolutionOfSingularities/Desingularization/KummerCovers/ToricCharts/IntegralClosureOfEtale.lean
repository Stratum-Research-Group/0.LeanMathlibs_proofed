import Mathlib

open TensorProduct

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

theorem isIntegralClosure_of_etale {R T C : Type*} [CommRing R] [CommRing T] [CommRing C] [Algebra T C]
    [Algebra.Etale T C] [Algebra R C] (w : R) (t₀ : T) (ht₀ : t₀ ∈ nonZeroDivisors T)
    (hcl : ∀ z : Localization.Away t₀, IsIntegral T z → ∃ t, algebraMap T _ t = z)
    (hw : algebraMap R C w = algebraMap T C t₀)
    (hstar : ∀ c : C, ∃ (N : ℕ) (a : R), algebraMap T C t₀ ^ N * c = algebraMap R C a)
    [Algebra C (Localization.Away w)] [IsScalarTower R C (Localization.Away w)] [Module.Finite R C] :
    IsIntegralClosure C R (Localization.Away w) := by
  set L := Localization.Away w
  set t₁ := algebraMap T C t₀ with ht₁
  have hreg : IsSMulRegular C t₁ := by
    have h : IsSMulRegular T t₀ := fun a b hab => by
      have : (a - b) * t₀ = 0 := by
        rw [sub_mul]; simp only [smul_eq_mul] at hab; rw [mul_comm a, mul_comm b, hab, sub_self]
      exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 ht₀) _ this)
    exact h.of_flat
  have hreg' : ∀ (N : ℕ) (c : C), t₁ ^ N * c = 0 → c = 0 := by
    intro N c h
    have hN : IsSMulRegular C (t₁ ^ N) := hreg.pow N
    exact hN (by simpa [smul_eq_mul] using h)
  have hunit : IsUnit (algebraMap C L t₁) := by
    rw [← hw, ← IsScalarTower.algebraMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit w
  have hker : ∀ c : C, algebraMap C L c = 0 → ∃ N : ℕ, t₁ ^ N * c = 0 := by
    intro c hc
    obtain ⟨N, a, ha⟩ := hstar c
    have : algebraMap R L a = 0 := by
      rw [IsScalarTower.algebraMap_apply R C L, ← ha, map_mul, hc, mul_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers w) L a).1 this
    refine ⟨k + N, ?_⟩
    rw [pow_add, mul_assoc, ha, ← hw, ← map_pow, ← map_mul, hk, map_zero]
  have hinj : Function.Injective (algebraMap C L) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨N, hN⟩ := hker c hc
    exact hreg' N c hN
  have hloc : IsLocalization.Away t₁ L := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      simpa using hunit.pow k
    · intro z
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers w) z
      refine ⟨⟨algebraMap R C a, ⟨t₁ ^ k, k, rfl⟩⟩, ?_⟩
      have e1 : algebraMap C L (t₁ ^ k) = algebraMap R L (w ^ k) := by
        rw [IsScalarTower.algebraMap_apply R C L, map_pow (algebraMap R C), hw, map_pow]
      have e2 : algebraMap C L (algebraMap R C a) = algebraMap R L a :=
        (IsScalarTower.algebraMap_apply R C L a).symm
      simp only
      rw [e1, e2]
      exact IsLocalization.mk'_spec L a _
    · intro x y hxy
      obtain ⟨N, hN⟩ := hker (x - y) (by rw [map_sub, hxy, sub_self])
      exact ⟨⟨t₁ ^ N, N, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact hN⟩
  refine ⟨hinj, fun {z} => ⟨fun hz => ?_, ?_⟩⟩
  · have hzC : IsIntegral C z := hz.tower_top
    have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := T) (S := C) (B := Localization.Away t₀)
    let e : L ≃ₐ[C] C ⊗[T] Localization.Away t₀ := IsLocalization.algEquiv (Submonoid.powers t₁) L _
    have hz' : IsIntegral C (e z) := hzC.map e
    obtain ⟨x, hx⟩ := hbij.2 ⟨e z, hz'⟩
    have hrange : ∀ x : C ⊗[T] integralClosure T (Localization.Away t₀), ∃ c : C,
        algebraMap C (C ⊗[T] Localization.Away t₀) c =
          ((TensorProduct.toIntegralClosure T C (Localization.Away t₀) x : integralClosure C _) : C ⊗[T] Localization.Away t₀) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul c b =>
        obtain ⟨t, ht⟩ := hcl b.1 b.2
        refine ⟨algebraMap T C t * c, ?_⟩
        simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_id, id_eq, Subalgebra.coe_val, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        rw [← ht, show (algebraMap T (Localization.Away t₀)) t = t • 1 from Algebra.algebraMap_eq_smul_one t,
          ← TensorProduct.smul_tmul, Algebra.smul_def]
      | add x y hx hy =>
        obtain ⟨cx, hcx⟩ := hx
        obtain ⟨cy, hcy⟩ := hy
        exact ⟨cx + cy, by rw [map_add, hcx, hcy, map_add]; rfl⟩
    obtain ⟨c, hc⟩ := hrange x
    refine ⟨c, e.injective ?_⟩
    rw [AlgEquiv.commutes, hc, hx]
  · rintro ⟨c, rfl⟩
    exact (Algebra.IsIntegral.isIntegral c).map (IsScalarTower.toAlgHom R C L)

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
