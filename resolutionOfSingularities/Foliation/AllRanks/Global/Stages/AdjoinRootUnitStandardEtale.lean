import Mathlib
import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegrallyClosed_of_isNormalDomE (R : Subalgebra k E) (hR : IsNormalDomE R) :
    IsIntegrallyClosed R := by
  have hinj : Function.Injective (Algebra.ofId R E) := Subtype.val_injective
  let φ : FractionRing R →ₐ[R] E := IsFractionRing.liftAlgHom (K := FractionRing R) (g := Algebra.ofId R E) hinj
  refine (isIntegrallyClosed_iff (FractionRing R)).mpr ?_
  intro x hx
  have hφx : IsIntegral R (φ x) := hx.map φ
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hmem : φ (IsLocalization.mk' (FractionRing R) a b) ∈ fracE R := by
    refine ⟨a, a.2, (b : R), (b : R).2, ?_, ?_⟩
    · intro h; exact hb (Subtype.ext h)
    · simp only [φ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
      rfl
  refine ⟨⟨_, hR.2 _ hmem hφx⟩, ?_⟩
  apply φ.toRingHom.injective
  change φ (algebraMap R (FractionRing R) _) = _
  rw [φ.commutes]
  rfl

theorem isIntegral_of_pow_succ_mem (R : Subalgebra k E) (uu l : E) (n : ℕ) (hu : uu ∈ R)
    (hl : l ^ (n + 1) = uu) : IsIntegral R l := by
  refine ⟨X ^ (n + 1) - C ⟨uu, hu⟩, monic_X_pow_sub_C _ (Nat.succ_ne_zero n), ?_⟩
  simp [eval₂_sub, hl]

theorem exists_bezout_minpoly_derivative_of_root_unit [CharZero k] (R : Subalgebra k E) [IsIntegrallyClosed R] (uu l : E) (n : ℕ)
    (hu : uu ∈ R) (hu' : uu⁻¹ ∈ R) (hl : l ^ (n + 1) = uu) :
    ∃ p₁ p₂ : R[X], derivative (minpoly R l) * p₁ + minpoly R l * p₂ = 1 := by
  have hint := isIntegral_of_pow_succ_mem R uu l n hu hl
  by_cases h0 : uu = 0
  · have hl0 : l = 0 := pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp (hl.trans h0)
    subst hl0
    refine ⟨1, 0, ?_⟩
    have h := minpoly.eq_X_sub_C_of_algebraMap_inj (A := R) (B := E) 0 Subtype.val_injective
    rw [_root_.map_zero] at h
    rw [h, _root_.map_zero, sub_zero, derivative_X]; ring
  have hdvd : minpoly R l ∣ X ^ (n + 1) - C ⟨uu, hu⟩ := by
    apply minpoly.isIntegrallyClosed_dvd hint
    simp [hl]
  obtain ⟨q, hq⟩ := hdvd
  set f := minpoly R l
  have hd := congrArg derivative hq
  simp only [derivative_sub, derivative_X_pow, derivative_C, derivative_mul, sub_zero,
    Nat.add_sub_cancel] at hd
  let N : R := ((n + 1 : ℕ) : R)
  let c : R := algebraMap k R ((n + 1 : ℕ) : k)⁻¹ * ⟨uu⁻¹, hu'⟩
  have hNk : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hc : c * (N * ⟨uu, hu⟩) = 1 := by
    apply Subtype.ext
    have e1 : ((c * (N * ⟨uu, hu⟩) : R) : E)
        = algebraMap k E (((n + 1 : ℕ) : k)⁻¹ * ((n + 1 : ℕ) : k)) * (uu⁻¹ * uu) := by
      simp only [c, N, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, _root_.map_mul, _root_.map_natCast]
      push_cast
      ring
    rw [e1, inv_mul_cancel₀ hNk, _root_.map_one, inv_mul_cancel₀ h0, one_mul]
    rfl
  have hc' : C c * (C N * C ⟨uu, hu⟩) = 1 := by rw [← C_mul, ← C_mul, hc, C_1]
  refine ⟨C c * (q * X), C c * (derivative q * X - C N * q), ?_⟩
  linear_combination (-(C c * X)) * hd + (C c * C N) * hq + hc'

end Foliation.AllRanks.Global.Stages
