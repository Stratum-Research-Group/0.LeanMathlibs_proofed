import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
open AlgebraicGeometry Polynomial

universe u

section

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.monomial_mem_integralClosure_rees (I : Ideal A) : ∀ (i : ℕ) (y : A), y ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal I) ^ i →
    (monomial i y : A[X]) ∈ integralClosure (reesAlgebra I) A[X] := by
  intro i
  induction i with
  | zero =>
    intro y _
    rw [mem_integralClosure_iff]
    have e : (monomial 0 y : A[X]) =
        algebraMap (reesAlgebra I) A[X] ⟨C y, (reesAlgebra I).algebraMap_mem y⟩ := by
      show _ = C y
      simp
    rw [e]
    exact isIntegral_algebraMap
  | succ i ih =>
    intro y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have e : (monomial (i + 1) (a * b) : A[X]) = monomial 1 a * monomial i b := by
        rw [monomial_mul_monomial, add_comm]
      rw [e]
      have ha' : (monomial 1 a : A[X]) ∈ integralClosure (reesAlgebra I) A[X] :=
        (mem_integralClosure_iff _ _).2 ha
      exact Subalgebra.mul_mem _ ha' (ih b hb)
    · intro x z hx hz
      rw [(monomial (i + 1)).map_add]
      exact Subalgebra.add_mem _ hx hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.integrallyClosedIdeal_integralClosureIdeal (I : Ideal A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal I) := by
  rintro x ⟨n, c, -, hc, he⟩
  show IsIntegral (reesAlgebra I) (monomial 1 x : A[X])
  let Cl := integralClosure (reesAlgebra I) A[X]
  let b : Fin n → Cl := fun i =>
    ⟨monomial (n - i) (c (n - i)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.monomial_mem_integralClosure_rees I _ _ (hc _)⟩
  have hint : IsIntegral Cl (monomial 1 x : A[X]) := by
    refine ⟨X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    have e : ∀ i : Fin n, algebraMap Cl A[X] (b i) * monomial 1 x ^ (i : ℕ)
        = monomial n (c (n - i) * x ^ (i : ℕ)) := by
      intro i
      show monomial (n - i) (c (n - i)) * monomial 1 x ^ (i : ℕ) = _
      rw [monomial_pow, one_mul, monomial_mul_monomial, Nat.sub_add_cancel i.2.le]
    simp only [e]
    rw [monomial_pow, one_mul, ← map_sum, ← map_add,
      Fin.sum_univ_eq_sum_range (fun i => c (n - i) * x ^ i) n, he, map_zero]
  exact isIntegral_trans _ hint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_integralClosurePow_one {X : Scheme.{u}} (I : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I 1) := fun U => by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.integrallyClosedIdeal_integralClosureIdeal _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.le_integralClosurePow_one {X : Scheme.{u}} (I : X.IdealSheafData) : I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I 1 := fun U => by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, pow_one]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _

section

open NNReal

variable {O : Type u} [CommRing O] (v : Valuation O ℝ≥0) (hv1 : ∀ x, v x ≤ 1)
include hv1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_pow_of_mem_pow {K : Ideal O} {m : ℝ≥0} (hK : ∀ a ∈ K, v a ≤ m) :
    ∀ (i : ℕ) (a : O), a ∈ K ^ i → v a ≤ m ^ i := by
  intro i
  induction i with
  | zero => intro a _; rw [pow_zero]; exact hv1 a
  | succ i ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [map_mul, pow_succ]
      exact mul_le_mul' (ih x hx) (hK y hy)
    · intro x y hx hy
      exact (v.map_add x y).trans (max_le hx hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_of_integralDependence {K : Ideal O} {m : ℝ≥0} (hK : ∀ a ∈ K, v a ≤ m) {x : O} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal K x) :
    v x ≤ m := by
  obtain ⟨n, c, hc, he⟩ := hx
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at he
    have : v x = 0 := by
      have h0 : (x : O) = 0 := by
        have := congrArg (· * x) he; simpa using this
      rw [h0, map_zero]
    rw [this] at hlt
    exact absurd hlt (not_lt.2 zero_le)
  have hxn : x ^ n = -∑ i ∈ Finset.range n, c (n - i) * x ^ i := eq_neg_of_add_eq_zero_left he
  have hpos : 0 < v x := lt_of_le_of_lt zero_le hlt
  have hlt' : v (∑ i ∈ Finset.range n, c (n - i) * x ^ i) < v x ^ n := by
    apply Valuation.map_sum_lt v (pow_pos hpos n).ne'
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    have hci := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_pow_of_mem_pow v hv1 hK (n - i) (c (n - i)) (hc _)
    calc v (c (n - i)) * v x ^ i ≤ m ^ (n - i) * v x ^ i := by gcongr
      _ < v x ^ (n - i) * v x ^ i := by
          apply mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by omega)) (pow_pos hpos _)
      _ = v x ^ n := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  rw [← map_pow, hxn, Valuation.map_neg] at hlt'
  exact lt_irrefl _ hlt'

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
