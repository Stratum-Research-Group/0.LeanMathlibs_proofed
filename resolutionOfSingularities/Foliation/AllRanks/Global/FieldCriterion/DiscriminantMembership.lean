import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion
open Polynomial

theorem derivative_minpoly_mul_mem_adjoin {A K L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {x : L} (hx : Algebra.adjoin K {x} = ⊤)
    (hAx : IsIntegral A x) {y : L} (hy : IsIntegral A y) :
    aeval x (derivative (minpoly K x)) * y ∈ Algebra.adjoin A {x} := by
  have hd := traceForm_dualSubmodule_adjoin A K hx hAx
  have hmem : y ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    have hz' : IsIntegral A z := by
      have : Algebra.adjoin A {x} ≤ integralClosure A L := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hAx
      exact this hz
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hI : IsIntegral A (Algebra.trace K L (y * z)) := Algebra.isIntegral_trace (hy.mul hz')
    exact IsIntegrallyClosed.isIntegral_iff.1 hI
  rw [hd] at hmem
  have hne : aeval x (derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  obtain ⟨w, hw, hwy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hmem
  rw [← hwy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact hw

theorem etale_of_isUnit_derivative_minpoly {A L C : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field L] [Algebra A L]
    [Module.IsTorsionFree A L] [CommRing C] [Algebra A C] (ι : C →ₐ[A] L) (hι : Function.Injective ι)
    (x : C) (hAx : IsIntegral A (ι x))
    (hunit : IsUnit (aeval x (derivative (minpoly A (ι x)))))
    (hgen : ∀ c : C, ∃ q : A[X], ∃ n : ℕ, c * aeval x (derivative (minpoly A (ι x))) ^ n = aeval x q) :
    Algebra.Etale A C := by
  set f := minpoly A (ι x) with hf
  let P : StandardEtalePair A := ⟨f, minpoly.monic hAx, derivative f, ⟨1, 0, 1, by ring⟩⟩
  have hfx : aeval x f = 0 := hι (by rw [← aeval_algHom_apply, _root_.map_zero]; exact minpoly.aeval A (ι x))
  have hmap : P.HasMap x := ⟨hfx, hunit⟩
  have hdvd : ∀ q : A[X], aeval x q = 0 → f ∣ q := fun q hq =>
    minpoly.isIntegrallyClosed_dvd hAx (by rw [aeval_algHom_apply, hq, _root_.map_zero])
  have hbij : Function.Bijective (P.lift x hmap) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      let Q : StandardEtalePresentation A P.Ring :=
        ⟨P, P.X, P.hasMap_X, by simpa using Function.bijective_id⟩
      obtain ⟨q, n, hq⟩ := Q.exists_mul_aeval_x_g_pow_eq_aeval_x z
      change z * aeval P.X P.g ^ n = aeval P.X q at hq
      have h1 : aeval x q = 0 := by
        have := congrArg (P.lift x hmap) hq
        rw [_root_.map_mul, hz, zero_mul, ← aeval_algHom_apply, P.lift_X] at this
        exact this.symm
      obtain ⟨r, rfl⟩ := hdvd q h1
      have h2 : aeval P.X (f * r) = 0 := by rw [_root_.map_mul, P.hasMap_X.1, zero_mul]
      have hu : IsUnit (aeval P.X P.g ^ n) := P.hasMap_X.2.pow n
      rw [h2] at hq
      exact hu.mul_left_eq_zero.1 hq
    · intro c
      obtain ⟨q, n, hq⟩ := hgen c
      refine ⟨aeval P.X q * ((P.hasMap_X.2.unit⁻¹ : P.Ringˣ) : P.Ring) ^ n, ?_⟩
      have hinv : P.lift x hmap ((P.hasMap_X.2.unit⁻¹ : P.Ringˣ) : P.Ring) * aeval x (derivative f) = 1 := by
        have := congrArg (P.lift x hmap) (P.hasMap_X.2.unit.inv_mul)
        rw [_root_.map_mul, _root_.map_one] at this
        rw [← this]
        congr 1
        change aeval x P.g = P.lift x hmap (aeval P.X P.g)
        rw [← aeval_algHom_apply, P.lift_X]
      rw [_root_.map_mul, _root_.map_pow, ← aeval_algHom_apply, P.lift_X, ← hq, mul_assoc, ← mul_pow,
        mul_comm (aeval x (derivative f)), hinv, one_pow, mul_one]
  have : Algebra.IsStandardEtale A C := ⟨⟨⟨P, x, hmap, hbij⟩⟩⟩
  infer_instance

end Foliation.AllRanks.Global.FieldCriterion
