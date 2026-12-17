import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

section Frac

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]

theorem fractionRingDerivation_algebraMap (D : Derivation k A A) (a : A) :
    fractionRingDerivation D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) :=
  Derivation.localizationMap_algebraMap D (nonZeroDivisors A) a

theorem eq_fractionRingDerivation (D : Derivation k A A) (D' : Derivation k (FractionRing A) (FractionRing A))
    (h : ∀ a : A, D' (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a)) :
    D' = fractionRingDerivation D :=
  Derivation.localization_ext (nonZeroDivisors A) fun a => by rw [h a, fractionRingDerivation_algebraMap]

theorem fractionRingDerivation_lie (D E : Derivation k A A) : fractionRingDerivation ⁅D, E⁆ = ⁅fractionRingDerivation D, fractionRingDerivation E⁆ :=
  (eq_fractionRingDerivation _ _ fun a => by
    rw [Derivation.commutator_apply, fractionRingDerivation_algebraMap, fractionRingDerivation_algebraMap, fractionRingDerivation_algebraMap,
      fractionRingDerivation_algebraMap, Derivation.commutator_apply, map_sub]).symm

theorem fractionRingDerivation_zero : fractionRingDerivation (0 : Derivation k A A) = 0 :=
  (eq_fractionRingDerivation _ _ fun a => by simp).symm

end Frac

theorem fracDerivationExtendsUniquely : FracDerivationExtendsUniquely.{u, v} := by
  intro k _ A _ _ _ D
  exact ⟨fractionRingDerivation_algebraMap D, eq_fractionRingDerivation D, fractionRingDerivation_lie D⟩

section Frame

variable {K : Type u} [Field K] {σ : Type v}

theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ K) :
    MvPowerSeries.pderiv (R := K) i (MvPowerSeries.pderiv (R := K) j f) = MvPowerSeries.pderiv (R := K) j (MvPowerSeries.pderiv (R := K) i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext n
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  rw [add_right_comm n (Finsupp.single i 1)]
  ring

variable [DecidableEq σ]

theorem logFrameDerivation_X (B : Finset σ) (a b : σ) :
    logFrameDerivation K B a (X b) = if a = b then (if a ∈ B then X a else 1) else 0 := by
  unfold logFrameDerivation
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]; split_ifs <;> simp [Derivation.smul_apply]
  · rw [if_neg hab]
    have : MvPowerSeries.pderiv (R := K) a (X b : MvPowerSeries σ K) = 0 := pderiv_X_of_ne (Ne.symm hab)
    split_ifs <;> simp [Derivation.smul_apply, this]

theorem logFrameDerivation_lie_eq_zero (B : Finset σ) (i j : σ) : ⁅logFrameDerivation K B i, logFrameDerivation K B j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; exact lie_self _
  refine Derivation.ext fun f => ?_
  have hc := pderiv_comm (K := K) i j f
  have h1 : MvPowerSeries.pderiv (R := K) i (X j : MvPowerSeries σ K) = 0 := pderiv_X_of_ne (Ne.symm hij)
  have h2 : MvPowerSeries.pderiv (R := K) j (X i : MvPowerSeries σ K) = 0 := pderiv_X_of_ne hij
  rw [Derivation.commutator_apply, Derivation.zero_apply]
  unfold logFrameDerivation
  split_ifs <;>
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, h1, h2, hc, MulZeroClass.mul_zero, MulZeroClass.zero_mul,
      smul_zero, add_zero, zero_add] <;> ring

theorem meromorphicLogFrameDerivation_lie_eq_zero (B : Finset σ) (i j : σ) : ⁅meromorphicLogFrameDerivation K B i, meromorphicLogFrameDerivation K B j⁆ = 0 := by
  unfold meromorphicLogFrameDerivation
  rw [← fractionRingDerivation_lie, logFrameDerivation_lie_eq_zero, fractionRingDerivation_zero]

end Frame

theorem logFrameCommutes : LogFrameCommutes.{u, v} := by
  intro K _ σ _ B i j
  exact ⟨logFrameDerivation_lie_eq_zero B i j, meromorphicLogFrameDerivation_lie_eq_zero B i j⟩

section Dual

variable {K : Type u} [Field K] {σ : Type v} [DecidableEq σ]

theorem algebraMap_X_ne_zero (j : σ) :
    algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro h
  have := congrArg (coeff (Finsupp.single j 1)) h
  simp [coeff_X] at this

theorem meromorphicLogFrameDerivation_X (B : Finset σ) (a b : σ) :
    meromorphicLogFrameDerivation K B a (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X b)) =
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (if a = b then (if a ∈ B then X a else 1) else 0) := by
  unfold meromorphicLogFrameDerivation
  rw [fractionRingDerivation_algebraMap, logFrameDerivation_X]

end Dual

theorem logFrameDualBasis : LogFrameDualBasis.{u, v} := by
  intro K _ σ _ _ B j
  refine ⟨?_, ?_, ?_⟩
  · funext i
    unfold coeffFieldLogFrameComponents
    rw [logFrameDerivation_X]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, Pi.single_eq_same]
      split_ifs
      · rw [div_self (algebraMap_X_ne_zero j)]
      · rw [map_one]
    · rw [Pi.single_eq_of_ne (Ne.symm hji)]
      split_ifs <;> simp
  · intro hj
    funext J
    unfold logDifferential ofCoeffs
    rw [meromorphicLogFrameDerivation_X]
    by_cases hJ : J 0 = j
    · rw [hJ, if_pos rfl, if_pos hj, Pi.single_eq_same, div_self (algebraMap_X_ne_zero j)]
    · rw [if_neg hJ, Pi.single_eq_of_ne hJ]; simp
  · intro hj
    funext J
    unfold differential ofCoeffs
    rw [meromorphicLogFrameDerivation_X]
    by_cases hJ : J 0 = j
    · rw [hJ, if_pos rfl, if_neg hj, Pi.single_eq_same, map_one]
    · rw [if_neg hJ, Pi.single_eq_of_ne hJ, map_zero]

end Foliation.CodimOne.PowerSeries
