import Mathlib
import Foliation.Algebra.SeidenbergStatement

namespace Foliation.Algebra
open Finset PowerSeries

variable {K : Type*} [Field K] [CharZero K]

noncomputable def dividedIterate (D : Derivation ℤ K K) (n : ℕ) (f : K) : K :=
  ((n.factorial : ℚ)⁻¹) • (((D : K →ₗ[ℤ] K) ^ n) f)

lemma dividedIterate_zero (D : Derivation ℤ K K) (f : K) : dividedIterate D 0 f = f := by simp [dividedIterate]

lemma dividedIterate_one (D : Derivation ℤ K K) (f : K) : dividedIterate D 1 f = D f := by simp [dividedIterate]

lemma dividedIterate_add (D : Derivation ℤ K K) (n : ℕ) (f g : K) : dividedIterate D n (f + g) = dividedIterate D n f + dividedIterate D n g := by
  simp [dividedIterate, smul_add]

lemma dividedIterate_apply_zero (D : Derivation ℤ K K) (n : ℕ) : dividedIterate D n 0 = 0 := by simp [dividedIterate]

lemma derivation_dividedIterate (D : Derivation ℤ K K) (n : ℕ) (f : K) :
    D (dividedIterate D n f) = ((n + 1 : ℕ) : K) * dividedIterate D (n + 1) f := by
  have h1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [dividedIterate]
  rw [map_rat_smul, pow_succ', Module.End.mul_apply, Nat.factorial_succ, Rat.smul_def,
    Rat.smul_def]
  change _ = _ * (_ * D (((D : K →ₗ[ℤ] K) ^ n) f))
  push_cast
  field_simp

lemma dividedIterate_mul (D : Derivation ℤ K K) (n : ℕ) (f g : K) :
    dividedIterate D n (f * g) = ∑ p ∈ HasAntidiagonal.antidiagonal n, dividedIterate D p.1 f * dividedIterate D p.2 g := by
  induction n with
  | zero => simp [dividedIterate_zero]
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn
    rw [← derivation_dividedIterate, ih, map_sum]
    have h1 : ∀ p : ℕ × ℕ, D (dividedIterate D p.1 f * dividedIterate D p.2 g) =
        ((p.1 + 1 : ℕ) : K) * dividedIterate D (p.1 + 1) f * dividedIterate D p.2 g +
          dividedIterate D p.1 f * (((p.2 + 1 : ℕ) : K) * dividedIterate D (p.2 + 1) g) := by
      intro p
      rw [Derivation.leibniz, derivation_dividedIterate, derivation_dividedIterate, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [h1, sum_add_distrib]
    have h2 : ((n + 1 : ℕ) : K) * ∑ p ∈ HasAntidiagonal.antidiagonal (n + 1), dividedIterate D p.1 f * dividedIterate D p.2 g =
        ∑ p ∈ HasAntidiagonal.antidiagonal (n + 1), ((p.1 : ℕ) : K) * dividedIterate D p.1 f * dividedIterate D p.2 g +
          ∑ p ∈ HasAntidiagonal.antidiagonal (n + 1), dividedIterate D p.1 f * (((p.2 : ℕ) : K) * dividedIterate D p.2 g) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp]
      push_cast
      ring
    rw [h2, Nat.sum_antidiagonal_succ,
      Nat.sum_antidiagonal_succ' (f := fun p => dividedIterate D p.1 f * (((p.2 : ℕ) : K) * dividedIterate D p.2 g))]
    simp

noncomputable def derivationExpSeries (D : Derivation ℤ K K) : K →+* PowerSeries K where
  toFun f := PowerSeries.mk fun n => dividedIterate D n f
  map_one' := by
    ext n
    cases n with
    | zero => simp [dividedIterate_zero]
    | succ n =>
      simp only [coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, dividedIterate]
      rw [pow_succ, Module.End.mul_apply]
      simp
  map_mul' f g := by
    ext n
    simp [coeff_mul, dividedIterate_mul]
  map_zero' := by ext n; simp [dividedIterate_apply_zero]
  map_add' f g := by ext n; simp [dividedIterate_add]

lemma coeff_derivationExpSeries (D : Derivation ℤ K K) (n : ℕ) (f : K) : coeff n (derivationExpSeries D f) = dividedIterate D n f := by
  simp [derivationExpSeries]

end Foliation.Algebra

namespace Foliation.Algebra
open Finset PowerSeries

section Key
variable {K : Type*} [Field K] [CharZero K]

lemma constantCoeff_derivationExpSeries (D : Derivation ℤ K K) (f : K) : constantCoeff (derivationExpSeries D f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivationExpSeries, dividedIterate_zero]

lemma mem_range_powerSeries_map_subtype_iff (S : Subring K) (p : PowerSeries K) :
    p ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, coeff n p ∈ S := by
  constructor
  · rintro ⟨q, rfl⟩ n
    rw [coeff_map]
    exact (coeff n q).2
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨coeff n p, h n⟩, ?_⟩
    ext n
    simp

lemma mul_mul_derivation_pow_mem_of_mul_pow_mem (D : Derivation ℤ K K) (S : Subring K) (hS : ∀ s ∈ S, D s ∈ S)
    (hQ : ∀ q : ℚ, (q : K) ∈ S) (ρ x : K) (hx : ∀ n : ℕ, ρ * x ^ n ∈ S) (k : ℕ) :
    ρ * ρ * (D x) ^ k ∈ S := by
  set T := (PowerSeries.map S.subtype).range with hT
  have hE : ∀ s ∈ S, ∀ n, dividedIterate D n s ∈ S := by
    intro s hs n
    have hit : ∀ m : ℕ, ((D : K →ₗ[ℤ] K) ^ m) s ∈ S := by
      intro m
      induction m with
      | zero => simpa using hs
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hS _ ih
    simp only [dividedIterate]
    rw [Rat.smul_def]
    exact S.mul_mem (hQ _) (hit n)
  have hsig : ∀ s ∈ S, derivationExpSeries D s ∈ T := fun s hs =>
    (mem_range_powerSeries_map_subtype_iff S _).2 fun n => by rw [coeff_derivationExpSeries]; exact hE s hs n
  have hC : ∀ s ∈ S, PowerSeries.C s ∈ T := fun s hs =>
    (mem_range_powerSeries_map_subtype_iff S _).2 fun n => by
      rw [coeff_C]; split_ifs
      · exact hs
      · exact S.zero_mem

  have hQmem : PowerSeries.C ρ * derivationExpSeries D ρ * (derivationExpSeries D x - PowerSeries.C x) ^ k ∈ T := by
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine T.sum_mem fun m _ => ?_
    have e : PowerSeries.C ρ * derivationExpSeries D ρ *
        (derivationExpSeries D x ^ m * (-PowerSeries.C x) ^ (k - m) * (k.choose m : PowerSeries K)) =
        derivationExpSeries D (ρ * x ^ m) * PowerSeries.C ((-1) ^ (k - m) * (ρ * x ^ (k - m))) *
          (k.choose m : PowerSeries K) := by
      rw [map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_neg, _root_.map_one, neg_pow]
      ring
    rw [e]
    refine T.mul_mem (T.mul_mem (hsig _ (hx m)) (hC _ (S.mul_mem ?_ (hx _)))) (natCast_mem T _)
    exact S.pow_mem (S.neg_mem S.one_mem) _

  set W : PowerSeries K := PowerSeries.mk fun n => dividedIterate D (n + 1) x with hW
  have hXW : derivationExpSeries D x - PowerSeries.C x = PowerSeries.X * W := by
    ext n
    cases n with
    | zero => simp [constantCoeff_derivationExpSeries]
    | succ n => simp [coeff_derivationExpSeries, hW, coeff_succ_X_mul]
  have hcoeff : coeff k (PowerSeries.C ρ * derivationExpSeries D ρ * (derivationExpSeries D x - PowerSeries.C x) ^ k) =
      ρ * ρ * (D x) ^ k := by
    rw [hXW, mul_pow, show PowerSeries.C ρ * derivationExpSeries D ρ * (PowerSeries.X ^ k * W ^ k) =
      PowerSeries.X ^ k * (PowerSeries.C ρ * derivationExpSeries D ρ * W ^ k) by ring, coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
    have hW0 : constantCoeff W = D x := by
      rw [← coeff_zero_eq_constantCoeff_apply, hW, coeff_mk, zero_add, dividedIterate_one]
    simp [constantCoeff_derivationExpSeries, hW0]
  rw [← hcoeff]
  exact (mem_range_powerSeries_map_subtype_iff S _).1 hQmem k

end Key

end Foliation.Algebra

namespace Foliation.Algebra
open PowerSeries

section Main
variable {A : Type*} {K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℚ A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] [IsNoetherianRing A] [IsFractionRing A K] in
include A in
lemma charZero_of_algebra_rat_fractionRing : CharZero K := by
  let f : ℚ →+* K := (algebraMap A K).comp (algebraMap ℚ A)
  exact (RingHom.charZero_iff f.injective).mp inferInstance

theorem derivation_mem_integralClosure_of_fractionField (D : Derivation ℤ K K)
    (hD : ∀ a : A, D (algebraMap A K a) ∈ (algebraMap A K).range)
    (x : K) (hx : x ∈ integralClosure A K) : D x ∈ integralClosure A K := by
  have := charZero_of_algebra_rat_fractionRing (A := A) (K := K)
  set S := (algebraMap A K).range with hSdef
  have hS : ∀ s ∈ S, D s ∈ S := by rintro _ ⟨a, rfl⟩; exact hD a
  have hQ : ∀ q : ℚ, (q : K) ∈ S := fun q =>
    ⟨algebraMap ℚ A q, by rw [← RingHom.comp_apply, eq_ratCast]⟩
  obtain ⟨r, hr, hrx⟩ := IsIntegral.isAlmostIntegral (R := A) hx
  have hx' : ∀ n : ℕ, algebraMap A K r * x ^ n ∈ S := fun n => by
    rw [← Algebra.smul_def]; exact hrx n
  have hk := mul_mul_derivation_pow_mem_of_mul_pow_mem D S hS hQ (algebraMap A K r) x hx'
  have hai : IsAlmostIntegral A (D x) :=
    ⟨r * r, mul_mem hr hr, fun n => by rw [Algebra.smul_def, map_mul]; exact hk n⟩
  exact isAlmostIntegral_iff_isIntegral.mp hai

variable (R : Type*) [CommRing R] [Algebra R A] [Algebra R K] [IsScalarTower R A K]

noncomputable def derivationExtendFractionField (D : Derivation R A A) : Derivation R K K :=
  haveI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  ((LinearMap.liftBaseChange K ((Algebra.linearMap A K).compDer D).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A K).symm.toLinearMap).compDer
    (KaehlerDifferential.D R K)

omit [IsDomain A] [IsNoetherianRing A] [Algebra ℚ A] in
lemma derivationExtendFractionField_algebraMap (D : Derivation R A A) (a : A) :
    derivationExtendFractionField R D (algebraMap A K a) = algebraMap A K (D a) := by
  have : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  simp [derivationExtendFractionField, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end Main
end Foliation.Algebra

namespace Foliation.Algebra

section Ext
variable {A : Type*} {K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℚ A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  (R : Type*) [CommRing R] [Algebra R A] [Algebra R K] [IsScalarTower R A K]

lemma derivationExtendFractionField_mem_integralClosure (D : Derivation R A A) (x : K) (hx : x ∈ integralClosure A K) :
    derivationExtendFractionField R D x ∈ integralClosure A K :=
  derivation_mem_integralClosure_of_fractionField ((derivationExtendFractionField R D).restrictScalars ℤ) (fun a => ⟨D a, by simp [derivationExtendFractionField_algebraMap]⟩) x hx

noncomputable def derivationExtendIntegralClosure (D : Derivation R A A) :
    Derivation R (integralClosure A K) (integralClosure A K) :=
  Derivation.mk'
    { toFun := fun y => ⟨derivationExtendFractionField (K := K) R D (y : K), derivationExtendFractionField_mem_integralClosure (K := K) R D (y : K) y.2⟩
      map_add' := fun y z => Subtype.ext (by simp)
      map_smul' := fun c y => Subtype.ext (by simp) }
    (fun y z => Subtype.ext (by simp [Derivation.leibniz]))

lemma derivationExtendIntegralClosure_algebraMap (D : Derivation R A A) (a : A) :
    derivationExtendIntegralClosure R (K := K) D (algebraMap A (integralClosure A K) a) = algebraMap A (integralClosure A K) (D a) :=
  Subtype.ext (by simp [derivationExtendIntegralClosure, derivationExtendFractionField_algebraMap])

omit [IsNoetherianRing A] [Algebra ℚ A] in
lemma derivation_integralClosure_ext (D : Derivation R A A)
    (D1 D2 : Derivation R (integralClosure A K) (integralClosure A K))
    (h1 : ∀ a : A, D1 (algebraMap A (integralClosure A K) a) =
      algebraMap A (integralClosure A K) (D a))
    (h2 : ∀ a : A, D2 (algebraMap A (integralClosure A K) a) =
      algebraMap A (integralClosure A K) (D a)) : D1 = D2 := by
  refine Derivation.ext fun y => ?_
  obtain ⟨a, b, hb, hy⟩ := IsFractionRing.div_surjective (A := A) (y : K)
  have hb0 : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hkey : algebraMap A (integralClosure A K) b * y = algebraMap A (integralClosure A K) a := by
    apply Subtype.ext
    simp [← hy]
    exact mul_div_cancel₀ _ hb0
  have e1 := congrArg D1 hkey
  have e2 := congrArg D2 hkey
  rw [Derivation.leibniz, h1, h1, smul_eq_mul, smul_eq_mul] at e1
  rw [Derivation.leibniz, h2, h2, smul_eq_mul, smul_eq_mul] at e2
  have hz : algebraMap A (integralClosure A K) b * (D1 y - D2 y) = 0 := by
    linear_combination e1 - e2
  have hb' : algebraMap A (integralClosure A K) b ≠ 0 := by
    intro h
    apply hb0
    simpa using congrArg Subtype.val h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb')

end Ext

universe u v w

theorem seidenbergDerivationIntegralClosure : SeidenbergDerivationIntegralClosure.{u, v, w} := by
  refine ⟨?_, ?_⟩
  · intro R A K _ _ _ _ _ _ _ _ _ D hD x hx
    exact derivation_mem_integralClosure_of_fractionField (D.restrictScalars ℤ) hD x hx
  · intro R A K _ _ _ _ _ _ _ _ _ _ _ D
    exact ⟨derivationExtendIntegralClosure R (K := K) D, derivationExtendIntegralClosure_algebraMap R D, fun D' h' => derivation_integralClosure_ext R D D' (derivationExtendIntegralClosure R (K := K) D) h'
      (derivationExtendIntegralClosure_algebraMap R D)⟩

end Foliation.Algebra
