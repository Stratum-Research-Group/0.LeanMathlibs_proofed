import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebraOfPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem radiusTorsorUnit_mul_algebraMap_div {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    radiusTorsorUnit m₁ m₂ r T * algebraMap K K' (m₁ / m₂) = T ^ r := by
  unfold radiusTorsorUnit
  rw [mul_comm, ← mul_assoc, ← map_mul, div_mul_div_comm, mul_comm m₁ m₂, div_self (mul_ne_zero h₂ h₁), map_one,
    one_mul]

theorem mem_of_radiusTorsorUnit_mem {R' : Subalgebra k K'} (hR : ∀ x : K', IsIntegral R' x → x ∈ R') {m₁ m₂ : K} {r : ℕ} {T : K'}
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hr : 0 < r) (hu : radiusTorsorUnit m₁ m₂ r T ∈ R') (hm : algebraMap K K' (m₁ / m₂) ∈ R') :
    T ∈ R' := by
  apply hR
  set c : R' := ⟨radiusTorsorUnit m₁ m₂ r T * algebraMap K K' (m₁ / m₂), mul_mem hu hm⟩
  refine ⟨X ^ r - Polynomial.C c, monic_X_pow_sub_C c (Nat.pos_iff_ne_zero.1 hr), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C]
  show T ^ r - (radiusTorsorUnit m₁ m₂ r T * algebraMap K K' (m₁ / m₂)) = 0
  rw [radiusTorsorUnit_mul_algebraMap_div h₁ h₂, sub_self]

theorem toFun_radiusTorsorUnit_mul (w' : LocalSeminorm k K') {m₁ m₂ : K} {r : ℕ} {T : K'} (hm₁ : IsUnitIn (comapBase w'.R) m₁) (hm₂ : m₂ ∈ comapBase w'.R)
    (hT : T ∈ w'.R) :
    w'.v (radiusTorsorUnit m₁ m₂ r T) * w'.v (algebraMap K K' m₁) = w'.v (algebraMap K K' m₂) * w'.v T ^ r := by
  have hq : algebraMap K K' (m₂ / m₁) ∈ w'.R := by
    rw [div_eq_mul_inv, map_mul]; exact mul_mem hm₂ hm₁.2.2
  have h1 : algebraMap K K' m₁ ∈ w'.R := hm₁.1
  unfold radiusTorsorUnit
  rw [w'.mul _ hq _ (pow_mem hT r), toFun_pow w' hT, mul_right_comm, ← w'.mul _ hq _ h1, ← map_mul,
    div_mul_cancel₀ _ hm₁.2.1]

theorem toFun_algebraMap_ne_zero (w' : LocalSeminorm k K') {m : K} (hm : IsUnitIn (comapBase w'.R) m) : w'.v (algebraMap K K' m) ≠ 0 := by
  rw [Ne, w'.supp (algebraMap K K' m) hm.1, not_not]; exact isUnitIn_comapBase_iff.1 hm

theorem toFun_eq_one_of_isUnitIn (w : LocalSeminorm k K') {R : Subalgebra k K'} (hc : w.IsCentredAt R) {x : K'} (hx : IsUnitIn R x) :
    w.v x = 1 := by
  have h1 := (hc.2 x hx.1).1
  have h2 := (hc.2 x⁻¹ hx.2.2).1
  have hm := w.mul x (hc.1 hx.1) x⁻¹ (hc.1 hx.2.2)
  rw [mul_inv_cancel₀ hx.2.1, w.one] at hm
  nlinarith [w.nonneg x, w.nonneg x⁻¹]

theorem toFun_radiusTorsorUnit_eq_one_iff (w' : LocalSeminorm k K') {m₁ m₂ : K} {r : ℕ} {T : K'} (hm₁ : IsUnitIn (comapBase w'.R) m₁)
    (hm₂ : m₂ ∈ comapBase w'.R) (hT : T ∈ w'.R) :
    w'.v (radiusTorsorUnit m₁ m₂ r T) = 1 ↔ w'.v T ^ r * w'.v (algebraMap K K' m₂) = w'.v (algebraMap K K' m₁) := by
  have h := toFun_radiusTorsorUnit_mul w' hm₁ hm₂ hT (r := r)
  have hne := toFun_algebraMap_ne_zero w' hm₁
  constructor
  · intro h1
    rw [h1, one_mul] at h
    rw [h, mul_comm]
  · intro h2
    rw [mul_comm (w'.v (algebraMap K K' m₂)), h2] at h
    exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
