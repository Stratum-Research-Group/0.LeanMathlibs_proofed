import Foliation.Curves.GlobalStep.CoordinateFieldFractions

namespace Foliation.Curves.GlobalStep
open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

theorem val_nonneg_of_isIntegral (x : K) (hx : IsIntegral D.coordinateValuationRing x) : 0 ≤ D.μ x := by
  by_contra hneg
  rw [not_le] at hneg
  have hx0 : x ≠ 0 := by rintro rfl; simp at hneg
  obtain ⟨a, ha⟩ := val_exists_intCast_of_ne_zero D.μ x hx0
  have ha' : a < 0 := by rw [ha] at hneg; exact_mod_cast hneg
  obtain ⟨p, hpm, hp⟩ := hx
  rw [hpm.as_sum, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hp
  set d := p.natDegree
  have hxd : D.μ (x ^ d) = ((d * a : ℤ) : WithTop ℤ) := by
    rw [D.μ.map_pow, ha]; norm_cast
  have h1 : D.μ (x ^ d) = D.μ (∑ i ∈ Finset.range d,
      (C (p.coeff i) * X ^ i).eval₂ (algebraMap D.coordinateValuationRing K) x) := by
    rw [eq_neg_of_add_eq_zero_left hp, AddValuation.map_neg]
  have h2 : (((d - 1 : ℤ) * a : ℤ) : WithTop ℤ) ≤ D.μ (∑ i ∈ Finset.range d,
      (C (p.coeff i) * X ^ i).eval₂ (algebraMap D.coordinateValuationRing K) x) := by
    apply D.μ.map_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, D.μ.map_mul, D.μ.map_pow, ha]
    have hc : 0 ≤ D.μ (algebraMap D.coordinateValuationRing K (p.coeff i)) := ((D.mem_coordinateValuationRing _).mp (p.coeff i).2).2
    have hle : ((d - 1 : ℤ) * a : ℤ) ≤ (i : ℤ) * a := by nlinarith
    calc (((d - 1 : ℤ) * a : ℤ) : WithTop ℤ) ≤ (((i : ℤ) * a : ℤ) : WithTop ℤ) := by exact_mod_cast hle
      _ ≤ D.μ (algebraMap D.coordinateValuationRing K (p.coeff i)) + i • (a : WithTop ℤ) := by
        rw [show i • (a : WithTop ℤ) = (((i : ℤ) * a : ℤ) : WithTop ℤ) by norm_cast]
        exact le_add_of_nonneg_left hc
  rw [← h1, hxd] at h2
  have h3 : ((d - 1 : ℤ) * a) ≤ d * a := by exact_mod_cast h2
  nlinarith

abbrev valuationRingIntegralClosure : Subalgebra D.coordinateValuationRing K := integralClosure D.coordinateValuationRing K

theorem val_nonneg_of_mem_valuationRingIntegralClosure (b : D.valuationRingIntegralClosure) : 0 ≤ D.μ (b : K) := D.val_nonneg_of_isIntegral _ b.2

def positiveValueIdeal : Ideal D.valuationRingIntegralClosure where
  carrier := {b | 0 < D.μ (b : K)}
  add_mem' {a b} ha hb := lt_of_lt_of_le (lt_min ha hb) (D.μ.map_add _ _)
  zero_mem' := by show 0 < D.μ ((0 : D.valuationRingIntegralClosure) : K); simp
  smul_mem' c b hb := by
    show 0 < D.μ ((c * b : D.valuationRingIntegralClosure) : K)
    rw [MulMemClass.coe_mul, D.μ.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (D.val_nonneg_of_mem_valuationRingIntegralClosure c))

theorem mem_positiveValueIdeal (b : D.valuationRingIntegralClosure) : b ∈ D.positiveValueIdeal ↔ 0 < D.μ (b : K) := Iff.rfl

theorem not_mem_positiveValueIdeal_iff (b : D.valuationRingIntegralClosure) : b ∉ D.positiveValueIdeal ↔ D.μ (b : K) = 0 := by
  rw [mem_positiveValueIdeal, not_lt]
  exact ⟨fun h => le_antisymm h (D.val_nonneg_of_mem_valuationRingIntegralClosure b), fun h => h.le⟩

instance positiveValueIdeal_isPrime : D.positiveValueIdeal.IsPrime where
  ne_top' := by
    intro h
    have : (1 : D.valuationRingIntegralClosure) ∈ D.positiveValueIdeal := h ▸ Submodule.mem_top
    rw [mem_positiveValueIdeal] at this; simp at this
  mem_or_mem' {a b} hab := by
    rw [mem_positiveValueIdeal, mem_positiveValueIdeal] at *
    rw [MulMemClass.coe_mul, D.μ.map_mul] at hab
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have := add_le_add h.1 h.2
    rw [add_zero] at this
    exact absurd hab (not_lt.mpr this)

theorem s_mem_valuationRingIntegralClosure : D.s ∈ D.valuationRingIntegralClosure :=
  isIntegral_algebraMap (R := D.coordinateValuationRing) (x := (⟨D.s, D.mem_coordinateValuationRing_of_mem _ D.s_mem_coordinateField (by rw [D.val_s_eq_one]; norm_num)⟩ : D.coordinateValuationRing))

theorem positiveValueIdeal_ne_bot : D.positiveValueIdeal ≠ ⊥ := by
  intro h
  have : (⟨D.s, D.s_mem_valuationRingIntegralClosure⟩ : D.valuationRingIntegralClosure) ∈ D.positiveValueIdeal := by rw [mem_positiveValueIdeal]; show 0 < D.μ D.s; rw [D.val_s_eq_one]; norm_num
  rw [h, Ideal.mem_bot] at this
  exact D.s_ne_zero (congrArg Subtype.val this)

variable [CharZero k] [FiniteDimensional D.coordinateField K]

instance instCharZeroCoordinateField : CharZero D.coordinateField := charZero_of_injective_algebraMap (algebraMap k D.coordinateField).injective

instance instIsSeparableCoordinateField : Algebra.IsSeparable D.coordinateField K := Algebra.IsAlgebraic.isSeparable_of_perfectField

local instance : CommRing D.valuationRingIntegralClosure := D.valuationRingIntegralClosure.toCommRing
local instance : CommRing D.coordinateValuationRing := D.coordinateValuationRing.toCommRing
local instance : Algebra D.coordinateValuationRing D.valuationRingIntegralClosure :=
  D.valuationRingIntegralClosure.algebra

instance isDedekindDomain_valuationRingIntegralClosure : IsDedekindDomain D.valuationRingIntegralClosure :=
  integralClosure.isDedekindDomain D.coordinateValuationRing D.coordinateField K

instance finite_valuationRingIntegralClosure : Module.Finite D.coordinateValuationRing D.valuationRingIntegralClosure := by
  let R := D.coordinateValuationRing
  let C := D.valuationRingIntegralClosure
  letI aRC : Algebra R C := C.algebra
  letI aCK : Algebra C K := C.toAlgebra
  letI aRK : Algebra R K := R.toAlgebra
  letI : @IsScalarTower R C K aRC.toSMul aCK.toSMul aRK.toSMul :=
    @IsScalarTower.of_algebraMap_eq R C K R.toCommSemiring C.toCommSemiring inferInstance
      aRC aCK aRK (fun _ => rfl)
  letI : IsIntegralClosure C R K := integralClosure.isIntegralClosure R K
  exact IsIntegralClosure.finite R D.coordinateField K C

instance isFractionRing_valuationRingIntegralClosure : IsFractionRing D.valuationRingIntegralClosure K :=
  integralClosure.isFractionRing_of_finite_extension (A := D.coordinateValuationRing) D.coordinateField K

theorem exists_div_valuationRingIntegralClosure_of_val_nonneg (x : K) (hx : 0 ≤ D.μ x) :
    ∃ b c : D.valuationRingIntegralClosure, D.μ (c : K) = 0 ∧ x = (b : K) / (c : K) := by
  by_cases hx0 : x = 0
  · exact ⟨0, 1, by simp, by simp [hx0]⟩
  obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := D.valuationRingIntegralClosure) x
  have hb2' : (b2 : K) ≠ 0 := by
    intro h; apply nonZeroDivisors.ne_zero hb2; exact Subtype.ext h
  have hb1' : (b1 : K) ≠ 0 := by
    intro h; apply hx0; change (algebraMap D.valuationRingIntegralClosure K b1) / _ = 0; simp [show algebraMap D.valuationRingIntegralClosure K b1 = (b1 : K) from rfl, h]
  change 0 ≤ D.μ ((b1 : K) / (b2 : K)) at hx
  show ∃ b c : D.valuationRingIntegralClosure, D.μ (c : K) = 0 ∧ (b1 : K) / (b2 : K) = (b : K) / (c : K)
  let L := Localization.AtPrime D.positiveValueIdeal
  have hle := Ideal.primeCompl_le_nonZeroDivisors D.positiveValueIdeal
  have : IsDomain L := IsLocalization.isDomain_localization hle
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D.valuationRingIntegralClosure D.positiveValueIdeal_ne_bot L
  have hinj := IsLocalization.injective L hle
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap D.valuationRingIntegralClosure L b1) (algebraMap D.valuationRingIntegralClosure L b2)
  obtain ⟨⟨β, γ⟩, rfl⟩ := IsLocalization.mk'_surjective D.positiveValueIdeal.primeCompl c
  have hγ : D.μ ((γ : D.valuationRingIntegralClosure) : K) = 0 := (D.not_mem_positiveValueIdeal_iff _).mp γ.2
  have hγ0 : ((γ : D.valuationRingIntegralClosure) : K) ≠ 0 := D.ne_zero_of_val_eq_zero hγ
  have key : ∀ u v : D.valuationRingIntegralClosure, algebraMap D.valuationRingIntegralClosure L u * IsLocalization.mk' L β γ = algebraMap D.valuationRingIntegralClosure L v →
      (u : K) * (β : K) = (v : K) * (γ : K) := by
    intro u v h
    have h2 := congrArg (· * algebraMap D.valuationRingIntegralClosure L (γ : D.valuationRingIntegralClosure)) h
    simp only [mul_assoc, IsLocalization.mk'_spec] at h2
    rw [← _root_.map_mul, ← _root_.map_mul] at h2
    have := hinj h2
    exact_mod_cast congrArg Subtype.val this
  rcases hc with h | h
  ·
    have e := key b1 b2 h
    have hβ0 : (β : K) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e; exact mul_ne_zero hb2' hγ0 e.symm
    have hxe : (b1 : K) / (b2 : K) = (γ : K) / (β : K) := by
      rw [div_eq_div_iff hb2' hβ0]; rw [e]; ring
    by_cases hβQ : β ∈ D.positiveValueIdeal
    · exfalso
      rw [hxe, D.μ.map_div, hγ, zero_sub] at hx
      rw [mem_positiveValueIdeal] at hβQ
      have : (0 : WithTop ℤ) ≤ -D.μ β := hx
      obtain ⟨m, hm⟩ := val_exists_intCast_of_ne_zero D.μ _ hβ0
      rw [hm] at this hβQ
      have h1 : (0 : ℤ) ≤ -m := by exact_mod_cast this
      have h2 : (0 : ℤ) < m := by exact_mod_cast hβQ
      omega
    · exact ⟨γ, β, (D.not_mem_positiveValueIdeal_iff _).mp hβQ, hxe⟩
  ·
    have e := key b2 b1 h
    refine ⟨β, γ, hγ, ?_⟩
    rw [div_eq_div_iff hb2' hγ0, ← e]; ring

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
