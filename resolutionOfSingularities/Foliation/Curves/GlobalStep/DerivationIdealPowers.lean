import Foliation.Curves.GlobalStep.ChartsAndPositiveParts
import Foliation.Algebra.Seidenberg

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Compat.Torification Compat.Algebra PowerSeries Finset

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def CoeffsMemPow (B : Subalgebra k L) (J : Submodule B L) (n : ℕ) (p : PowerSeries L) : Prop := ∀ j, coeff j p ∈ J ^ n

theorem coeffsMemPow_mul {B : Subalgebra k L} {J : Submodule B L} {a b : ℕ} {p q : PowerSeries L} (hp : CoeffsMemPow B J a p)
    (hq : CoeffsMemPow B J b q) : CoeffsMemPow B J (a + b) (p * q) := by
  intro j
  rw [coeff_mul]
  refine Submodule.sum_mem _ (fun x _ => ?_)
  rw [pow_add]
  exact Submodule.mul_mem_mul (hp _) (hq _)

theorem coeffsMemPow_sum {B : Subalgebra k L} {J : Submodule B L} {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries L) (h : ∀ i ∈ s, CoeffsMemPow B J n (f i)) : CoeffsMemPow B J n (∑ i ∈ s, f i) := by
  intro j
  rw [map_sum]
  exact Submodule.sum_mem _ (fun i hi => h i hi j)

theorem coeffsMemPow_C {B : Subalgebra k L} {J : Submodule B L} {n : ℕ} {s : L} (hs : s ∈ J ^ n) : CoeffsMemPow B J n (C s) := by
  intro j
  rw [coeff_C]
  split_ifs
  · exact hs
  · exact Submodule.zero_mem _

theorem mem_pow_zero_of_mem {B : Subalgebra k L} (J : Submodule B L) {b : L} (hb : b ∈ B) : b ∈ J ^ 0 := by
  rw [pow_zero, Submodule.mem_one]
  exact ⟨⟨b, hb⟩, rfl⟩

theorem coeffsMemPow_natCast {B : Subalgebra k L} (J : Submodule B L) (c : ℕ) : CoeffsMemPow B J 0 (c : PowerSeries L) := by
  rw [show (c : PowerSeries L) = C (c : L) by simp]
  exact coeffsMemPow_C (mem_pow_zero_of_mem J (B.natCast_mem c))

theorem derivation_mem_pow_of_mem_pow {B : Subalgebra k L} (θ : Derivation k L L) (hθB : ∀ x ∈ B, θ x ∈ B) (J : Submodule B L)
    (hJ : ∀ y ∈ J, θ y ∈ J) : ∀ n, ∀ y ∈ J ^ n, θ y ∈ J ^ n
  | 0, y, hy => by
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨b, rfl⟩ := hy
    exact mem_pow_zero_of_mem J (hθB _ b.2)
  | n + 1, y, hy => by
    rw [pow_succ] at hy ⊢
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mul_mem_mul ha (hJ b hb)
      · rw [mul_comm b]; exact Submodule.mul_mem_mul (derivation_mem_pow_of_mem_pow θ hθB J hJ n a ha) hb
    · rw [map_add]; exact Submodule.add_mem _ ha hb

variable [CharZero k]

theorem mul_mul_derivation_pow_mem_pow {B : Subalgebra k L} (J : Submodule B L) (θ : Derivation k L L)
    (hD : ∀ n, ∀ y ∈ J ^ n, θ y ∈ J ^ n) (ρ x : L) (hx : ∀ n, ρ * x ^ n ∈ J ^ n) (kk : ℕ) :
    ρ * ρ * (θ x) ^ kk ∈ J ^ kk := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set D : Derivation ℤ L L := θ.restrictScalars ℤ with hDdef
  have hDv : ∀ y, D y = θ y := fun y => rfl
  have hq : ∀ (q : ℚ) (n : ℕ) (y : L), y ∈ J ^ n → (q : L) * y ∈ J ^ n := by
    intro q n y hy
    have hqB : (q : L) ∈ B := by rw [← map_ratCast (algebraMap k L) q]; exact B.algebraMap_mem _
    have := Submodule.smul_mem (J ^ n) (⟨(q : L), hqB⟩ : B) hy
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hE : ∀ n s, s ∈ J ^ n → ∀ j, Algebra.dividedIterate D j s ∈ J ^ n := by
    intro n s hs j
    have hit : ∀ m : ℕ, ((D : L →ₗ[ℤ] L) ^ m) s ∈ J ^ n := by
      intro m
      induction m with
      | zero => simpa using hs
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hD n _ ih
    simp only [Algebra.dividedIterate]
    rw [Rat.smul_def]
    exact hq _ n _ (hit j)
  have hsig : ∀ n s, s ∈ J ^ n → CoeffsMemPow B J n (Algebra.derivationExpSeries D s) := fun n s hs j => by
    rw [Algebra.coeff_derivationExpSeries]; exact hE n s hs j
  have hQmem : CoeffsMemPow B J kk (PowerSeries.C ρ * Algebra.derivationExpSeries D ρ * (Algebra.derivationExpSeries D x - PowerSeries.C x) ^ kk) := by
    rw [sub_eq_add_neg, add_pow, mul_sum]
    refine coeffsMemPow_sum _ _ (fun m hm => ?_)
    have hmk : m ≤ kk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have e : PowerSeries.C ρ * Algebra.derivationExpSeries D ρ *
        (Algebra.derivationExpSeries D x ^ m * (-PowerSeries.C x) ^ (kk - m) * (kk.choose m : PowerSeries L)) =
        Algebra.derivationExpSeries D (ρ * x ^ m) * PowerSeries.C ((((-1 : ℚ) ^ (kk - m) : ℚ) : L) * (ρ * x ^ (kk - m))) *
          (kk.choose m : PowerSeries L) := by
      rw [map_mul, map_pow, map_mul, map_mul, map_pow, neg_pow]
      push_cast
      rw [map_pow, map_neg, _root_.map_one]
      ring
    rw [e]
    have h1 := coeffsMemPow_mul (coeffsMemPow_mul (hsig m _ (hx m)) (coeffsMemPow_C (hq ((-1 : ℚ) ^ (kk - m)) _ _ (hx (kk - m))))) (coeffsMemPow_natCast J (kk.choose m))
    rwa [Nat.add_zero, Nat.add_sub_cancel' hmk] at h1
  set W : PowerSeries L := PowerSeries.mk fun n => Algebra.dividedIterate D (n + 1) x with hW
  have hXW : Algebra.derivationExpSeries D x - PowerSeries.C x = PowerSeries.X * W := by
    ext n
    cases n with
    | zero => simp [Algebra.constantCoeff_derivationExpSeries]
    | succ n => simp [Algebra.coeff_derivationExpSeries, hW, coeff_succ_X_mul]
  have hcoeff : coeff kk (PowerSeries.C ρ * Algebra.derivationExpSeries D ρ * (Algebra.derivationExpSeries D x - PowerSeries.C x) ^ kk) =
      ρ * ρ * (D x) ^ kk := by
    rw [hXW, mul_pow, show PowerSeries.C ρ * Algebra.derivationExpSeries D ρ * (PowerSeries.X ^ kk * W ^ kk) =
      PowerSeries.X ^ kk * (PowerSeries.C ρ * Algebra.derivationExpSeries D ρ * W ^ kk) by ring, coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
    have hW0 : constantCoeff W = D x := by
      rw [← coeff_zero_eq_constantCoeff_apply, hW, coeff_mk, zero_add, Algebra.dividedIterate_one]
    simp [Algebra.constantCoeff_derivationExpSeries, hW0]
  have := hQmem kk
  rw [hcoeff] at this
  exact this

end

end Foliation.Curves.GlobalStep.GluingBlowupData
