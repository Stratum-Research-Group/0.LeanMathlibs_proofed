import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IntegralClosurePowers
open AlgebraicGeometry Polynomial

universe u

section

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.monomial_mem_integralClosure_reesAlgebra (I : Ideal A) : ∀ (i : ℕ) (y : A), y ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal I) ^ i →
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.isIntegrallyClosedIdeal_integralClosureIdeal (I : Ideal A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal I) := by
  rintro x ⟨n, c, -, hc, he⟩
  show IsIntegral (reesAlgebra I) (monomial 1 x : A[X])
  let Cl := integralClosure (reesAlgebra I) A[X]
  let b : Fin n → Cl := fun i =>
    ⟨monomial (n - i) (c (n - i)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.monomial_mem_integralClosure_reesAlgebra I _ _ (hc _)⟩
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.isIntegrallyClosedIdealSheaf_integralClosurePow {X : Scheme.{u}} (I : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow I 1) := fun U => by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.isIntegrallyClosedIdeal_integralClosureIdeal _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IntegralClosurePowers
