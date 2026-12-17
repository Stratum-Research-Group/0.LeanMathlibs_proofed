import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.Unramified.Finite
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniquenessSupplement
section

open NNReal
open scoped TensorProduct

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_neg_one {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (-1) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), ← map_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_mk hN hξ]
  exact (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.eq_of_norm_sub_lt_one {R S B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] [CommRing B] [Algebra R B]
    (N : B → ℝ≥0) (hmul : ∀ x y, N (x * y) = N x * N y) (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hle : ∀ x, N x ≤ 1) (hz : ∀ x, N x = 0 ↔ x = 0) (hn1 : N (-1) = 1)
    (f g : S →ₐ[R] B) (hlt : ∀ s, N (f s - g s) < 1) : f = g := by
  have hneg : ∀ x, N (-x) = N x := fun x => by rw [neg_eq_neg_one_mul, hmul, hn1, one_mul]
  let φ := Algebra.TensorProduct.productMap f g
  have key : ∀ t : S ⊗[R] S, N (φ t - f (Algebra.TensorProduct.lmul' R t)) < 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero, sub_zero, (hz _).2 rfl]
      exact zero_lt_one
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        map_mul, ← mul_sub, hmul, ← neg_sub, hneg]
      calc N (f a) * N (f b - g b) ≤ 1 * N (f b - g b) :=
            mul_le_mul_of_nonneg_right (hle _) zero_le
        _ < 1 := by rw [one_mul]; exact hlt b
    | add x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact lt_of_le_of_lt (hadd _ _) (max_lt hx hy)
  have he1 : N (φ (Algebra.FormallyUnramified.elem R S) - 1) < 1 := by
    have := key (Algebra.FormallyUnramified.elem R S)
    rwa [Algebra.FormallyUnramified.lmul_elem, map_one] at this
  have hne : N (φ (Algebra.FormallyUnramified.elem R S)) ≠ 0 := by
    intro h0
    rw [(hz _).1 h0, zero_sub, hn1] at he1
    exact lt_irrefl _ he1
  ext s
  have h := congrArg φ (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem
    (R := R) (S := S) s)
  rw [map_mul, map_sub, map_zero, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at h
  have h3 := congrArg N h
  rw [hmul, (hz _).2 rfl] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact (sub_eq_zero.mp ((hz _).1 h4)).symm
  · exact absurd h4 hne

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartMapEqOfCoordsEq_of_untiltNormIsValuation {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {n : ℕ} {S : Type w} [CommRing S] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartMapUniqueness V n S := by
  intro C ξ η η' hξ ht hlt
  let _ := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : Algebra.FormallyUnramified (MvPolynomial (Fin n) ℤ) S := inferInstance
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) := (η.comp C.τ).toAlgebra
  have hτ : η'.comp C.τ = η.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((η'.comp C.τ).comp MvPolynomial.C)
        ((η.comp C.τ).comp MvPolynomial.C)) r
    · intro i
      exact (ht i).symm
  let f : S →ₐ[MvPolynomial (Fin n) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ := { η with commutes' := fun r => rfl }
  let g : S →ₐ[MvPolynomial (Fin n) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ :=
    { η' with commutes' := fun r => RingHom.congr_fun hτ r }
  have hfg := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.eq_of_norm_sub_lt_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_mul hN hξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_add_le hN hξ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_le_one hN hξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_eq_zero_iff hN hξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_neg_one hN hξ) f g hlt
  ext s
  exact congrArg (fun k : S →ₐ[MvPolynomial (Fin n) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ => k s) hfg

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniquenessSupplement
