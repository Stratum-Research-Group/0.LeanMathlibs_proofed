import Desingularization.FunctorialResolution.AdicRegularityDescent.Conditions
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup

open nonZeroDivisors

section

variable {A : Type u} [CommRing A] [IsDomain A]

noncomputable def awayToFractionRing (y : A) (hy : y ≠ 0) : Localization.Away y →ₐ[A] FractionRing A :=
  Localization.mapToFractionRing (FractionRing A) (Submonoid.powers y) (Localization.Away y)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hy)

theorem awayToFractionRing_injective (y : A) (hy : y ≠ 0) : Function.Injective (awayToFractionRing y hy) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers y) x
  have h := congrArg (awayToFractionRing y hy) (IsLocalization.mk'_spec (Localization.Away y) a s)
  rw [map_mul, hx, zero_mul, AlgHom.commutes] at h
  have ha : a = 0 := IsFractionRing.injective A (FractionRing A) (by rw [← h, map_zero])
  subst ha
  exact IsLocalization.mk'_zero s

theorem awayToFractionRing_algebraMap (y : A) (hy : y ≠ 0) (a : A) :
    awayToFractionRing y hy (algebraMap A (Localization.Away y) a) = algebraMap A (FractionRing A) a := by
  exact (awayToFractionRing y hy).commutes a

theorem awayToFractionRing_invSelf (y : A) (hy : y ≠ 0) :
    awayToFractionRing y hy (IsLocalization.Away.invSelf y) = (algebraMap A (FractionRing A) y)⁻¹ := by
  have h := congrArg (awayToFractionRing y hy)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away y) y)
  rw [map_mul, map_one, awayToFractionRing_algebraMap] at h
  exact eq_inv_of_mul_eq_one_right h

end

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem isFractionRing_subalgebra {B : Type*} [CommRing B] [Algebra B (FractionRing A)] (S : Subalgebra B (FractionRing A))
    (hA : ∀ a : A, algebraMap A (FractionRing A) a ∈ S) : IsFractionRing S (FractionRing A) := by
  have : FaithfulSMul S (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective S (FractionRing A)).2 Subtype.val_injective
  refine IsFractionRing.of_field S (FractionRing A) fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨⟨_, hA a⟩, ⟨_, hA b⟩, rfl⟩

theorem isUnit_subalgebra_iff {K B : Type*} [Field K] [CommRing B] [Algebra B K] (S : Subalgebra B K) (z : S) :
    IsUnit z ↔ (z : K) ≠ 0 ∧ (z : K)⁻¹ ∈ S := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : S) : K) * (((u⁻¹ : Sˣ) : S) : K) = 1 := by
      exact congrArg (fun x : S => (x : K)) u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact ((u⁻¹ : Sˣ) : S).2
  · rintro ⟨hz, hinv⟩
    refine IsUnit.of_mul_eq_one (b := (⟨(z : K)⁻¹, hinv⟩ : S)) ?_
    apply Subtype.ext
    simp [hz]

end

section

open Polynomial in
theorem isIntegral_of_monic_relation {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (y : L) (n : ℕ) (v : ℕ → R)
    (h : y ^ n + ∑ i ∈ Finset.range n, algebraMap R L (v (n - i)) * y ^ i = 0) : IsIntegral R y := by
  refine ⟨X ^ n + ∑ i ∈ Finset.range n, C (v (n - i)) * X ^ i, ?_, ?_⟩
  · apply monic_X_pow_add
    rw [Finset.sum_range (fun i => C (v (n - i)) * X ^ i)]
    exact degree_sum_fin_lt (fun i : Fin n => v (n - i))
  · simpa [eval₂_finsetSum] using h

theorem monic_relation_mul {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (b w : L) (n : ℕ) (c : ℕ → A)
    (h : b ^ n + ∑ i ∈ Finset.range n, algebraMap A L (c (n - i)) * b ^ i = 0) :
    (b * w) ^ n + ∑ i ∈ Finset.range n, (algebraMap A L (c (n - i)) * w ^ (n - i)) * (b * w) ^ i = 0 := by
  have key : (b * w) ^ n + ∑ i ∈ Finset.range n, (algebraMap A L (c (n - i)) * w ^ (n - i)) * (b * w) ^ i
      = w ^ n * (b ^ n + ∑ i ∈ Finset.range n, algebraMap A L (c (n - i)) * b ^ i) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have e : w ^ n = w ^ (n - i) * w ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
      rw [e]
      ring
  rw [key, h, mul_zero]

end

def subalgebraEquivOfMem {K B C : Type*} [CommRing K] [CommRing B] [CommRing C] [Algebra B K] [Algebra C K]
    (S : Subalgebra B K) (T : Subalgebra C K) (h : ∀ z, z ∈ S ↔ z ∈ T) : S ≃+* T where
  toFun z := ⟨z, (h z).1 z.2⟩
  invFun z := ⟨z, (h z).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup
