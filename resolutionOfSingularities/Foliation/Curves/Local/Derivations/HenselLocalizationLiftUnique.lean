import Foliation.Curves.Local.Derivations.HenselLocalizationLift

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {B : Type u} [CommRing B] [IsLocalRing B] [Algebra k B]
variable {S : Subalgebra k Ω} {φ : S →ₐ[k] B}

section
variable [HenselianLocalRing B] (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
  (hSn : IsIntegrallyClosed S)
include hφ hS hSn

theorem localizationLift_isRingLikeExtension {η : Ω} (hη : IsHenselRootMinpoly S η) : IsRingLikeExtension φ (localizationLift φ η) (adjoinLocalization S η) := by
  obtain ⟨hbm, -⟩ := rootInTarget_spec hφ hS hη
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨P1, Q1, h1, rfl⟩ _ ⟨P2, Q2, h2, rfl⟩
    have h12 : ‖aeval η (Q1 * Q2)‖ = 1 := by rw [_root_.map_mul, norm_mul, h1, h2, one_mul]
    rw [localizationLift_eq_div hφ hS hSn hη h1 rfl, localizationLift_eq_div hφ hS hSn hη h2 rfl,
      localizationLift_eq_div hφ hS hSn hη (P := P1 * Q2 + P2 * Q1) h12 (by
        simp only [_root_.map_add, _root_.map_mul]
        field_simp [ne_zero_of_norm_eq_one h1, ne_zero_of_norm_eq_one h2])]
    have u1 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h1)
    have u2 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h2)
    have u12 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h12)
    rw [mapEval_add, mapEval_mul, mapEval_mul]
    rw [mapEval_mul] at u12 ⊢
    set b := rootInTarget φ η
    set a1 := mapEval φ b P1
    set a2 := mapEval φ b P2
    set q1 := mapEval φ b Q1
    set q2 := mapEval φ b Q2
    set i12 := Ring.inverse (q1 * q2)
    set i1 := Ring.inverse q1
    set i2 := Ring.inverse q2
    linear_combination (-a1 * q2 * i12) * u1 + (a1 * i1) * u12 + (-a2 * q1 * i12) * u2 +
      (a2 * i2) * u12
  · rintro _ ⟨P1, Q1, h1, rfl⟩ _ ⟨P2, Q2, h2, rfl⟩
    have h12 : ‖aeval η (Q1 * Q2)‖ = 1 := by rw [_root_.map_mul, norm_mul, h1, h2, one_mul]
    rw [localizationLift_eq_div hφ hS hSn hη h1 rfl, localizationLift_eq_div hφ hS hSn hη h2 rfl,
      localizationLift_eq_div hφ hS hSn hη (P := P1 * P2) h12 (by simp only [_root_.map_mul]; rw [div_mul_div_comm])]
    have u1 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h1)
    have u2 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h2)
    have u12 := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm h12)
    rw [mapEval_mul] at u12 ⊢
    rw [mapEval_mul]
    set b := rootInTarget φ η
    set a1 := mapEval φ b P1
    set a2 := mapEval φ b P2
    set q1 := mapEval φ b Q1
    set q2 := mapEval φ b Q2
    set i12 := Ring.inverse (q1 * q2)
    set i1 := Ring.inverse q1
    set i2 := Ring.inverse q2
    linear_combination (-a1 * a2 * i12 * q1 * i1) * u2 + (-a1 * a2 * i12) * u1 +
      (a1 * a2 * i1 * i2) * u12
  · intro s
    rw [localizationLift_eq_div hφ hS hSn hη (P := C s) (Q := 1) (by simp) (by simp), mapEval_C, mapEval_one,
      Ring.inverse_one, mul_one]

theorem localizationLift_mem_maximalIdeal {η x : Ω} (hη : IsHenselRootMinpoly S η) (hx : x ∈ adjoinLocalization S η) (hlt : ‖x‖ < 1) :
    localizationLift φ η x ∈ maximalIdeal B := by
  obtain ⟨hbm, -⟩ := rootInTarget_spec hφ hS hη
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  rw [localizationLift_eq_div hφ hS hSn hη hQ rfl]
  refine Ideal.mul_mem_right _ _ (mapEval_mem_maximalIdeal_of_norm_aeval_lt_one hφ hS hη.2.1 hbm ?_)
  rwa [norm_div, hQ, div_one] at hlt

end

theorem isRingLikeExtension_apply_aeval {χ : Ω → B} {A : Subalgebra k Ω} (hSA : ∀ s ∈ S, s ∈ A)
    (hχ : IsRingLikeExtension φ χ A) {x : Ω} (hx : x ∈ A) (P : Polynomial S) :
    χ (aeval x P) = mapEval φ (χ x) P := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a
    rw [aeval_C, mapEval_C]
    exact hχ.2.2 a
  · intro p q hp hq
    rw [_root_.map_add, hχ.1 _ (aeval_mem_subalgebra_of_le A hSA hx p) _ (aeval_mem_subalgebra_of_le A hSA hx q), hp, hq, mapEval_add]
  · intro n a h
    have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp only [_root_.map_mul, _root_.map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e, hχ.2.1 _ (aeval_mem_subalgebra_of_le A hSA hx _) _ hx, h]
    simp only [mapEval, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_X, pow_succ, mul_assoc]

section
variable [HenselianLocalRing B] (hφ : MapIsLocal φ) (hS : ∀ s ∈ S, ‖s‖ ≤ 1)
  (hSn : IsIntegrallyClosed S)
include hφ hS hSn

theorem localizationLift_unique {η : Ω} (hη : IsHenselRootMinpoly S η) {χ : Ω → B} (hχ : IsRingLikeExtension φ χ (adjoinLocalization S η))
    (hχη : χ η ∈ maximalIdeal B) : ∀ z ∈ adjoinLocalization S η, χ z = localizationLift φ η z := by
  obtain ⟨hbm, hbr⟩ := rootInTarget_spec hφ hS hη
  have hSA : ∀ s ∈ S, s ∈ adjoinLocalization S η := fun s hs => subset_adjoinLocalization S η hs
  have hηA := self_mem_adjoinLocalization S η
  have h0 : χ 0 = 0 := by
    have := hχ.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    linear_combination -this
  have hroot : mapEval φ (χ η) (minpoly S η) = 0 := by
    rw [← isRingLikeExtension_apply_aeval hSA hχ hηA, minpoly.aeval, h0]
  have hb : χ η = rootInTarget φ η := root_mapEval_unique hφ _ hη.2.2 hχη hbm hroot hbr
  rintro z ⟨P, Q, hQ, rfl⟩
  rw [localizationLift_eq_div hφ hS hSn hη hQ rfl]
  have e : aeval η P / aeval η Q * aeval η Q = aeval η P :=
    div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hQ)
  have hm := hχ.2.1 _ ⟨P, Q, hQ, rfl⟩ _ (aeval_mem_subalgebra_of_le _ hSA hηA Q)
  rw [e, isRingLikeExtension_apply_aeval hSA hχ hηA, isRingLikeExtension_apply_aeval hSA hχ hηA, hb] at hm
  have u := Ring.mul_inverse_cancel _ (mapEval_isUnit_of_norm_aeval_eq_one hφ hS hη.2.1 hbm hQ)
  set c := χ (aeval η P / aeval η Q)
  set a := mapEval φ (rootInTarget φ η) P
  set q := mapEval φ (rootInTarget φ η) Q
  linear_combination (-c) * u - Ring.inverse q * hm

theorem localizationLift_compat {η1 η : Ω} (h1 : IsHenselRootMinpoly S η1) (h : IsHenselRootMinpoly S η) (hm : η1 ∈ adjoinLocalization S η) :
    ∀ z ∈ adjoinLocalization S η1, localizationLift φ η z = localizationLift φ η1 z := by
  have hle := adjoinLocalization_le_of_mem hm
  have hR := localizationLift_isRingLikeExtension hφ hS hSn h
  exact localizationLift_unique hφ hS hSn h1 (χ := localizationLift φ η)
    ⟨fun x hx y hy => hR.1 x (hle hx) y (hle hy), fun x hx y hy => hR.2.1 x (hle hx) y (hle hy),
      hR.2.2⟩ (localizationLift_mem_maximalIdeal hφ hS hSn h hm h1.2.1)

end

end Foliation.Curves.Local.Derivations
