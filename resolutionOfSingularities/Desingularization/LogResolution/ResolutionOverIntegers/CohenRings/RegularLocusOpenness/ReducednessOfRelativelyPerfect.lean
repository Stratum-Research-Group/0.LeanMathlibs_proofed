import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.RelativelyPerfectReduced
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts TensorProduct

theorem isReduced_of_flat_of_isRelativelyPerfect (p : ℕ) [hp : Fact p.Prime] (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [CharP A p] [CharP B p] [IsReduced A] (hfl : Module.Flat A B) (hrp : IsRelativelyPerfect p A B) : IsReduced B := by
  obtain ⟨ρ, hρ, hb⟩ := hrp
  have hΦ : Function.Injective (Algebra.linearMap A (FrobeniusTwist p A)) := frobenius_inj A p
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := B) _ hΦ
  have key : ∀ b : B, b ^ p = 0 → b = 0 := fun b h => by
    have h2 : (b ⊗ₜ[A] (1 : FrobeniusTwist p A) : B ⊗[A] FrobeniusTwist p A) = 0 :=
      hb.1 (((hρ b 1).trans (by rw [h, zero_mul])).trans (map_zero ρ).symm)
    have h3 : b ⊗ₜ[A] (1 : A) = 0 := h1 (by
      rw [LinearMap.lTensor_tmul, map_zero, Algebra.linearMap_apply, map_one]; exact h2)
    have := congrArg (TensorProduct.rid A B) h3
    simpa using this
  refine ⟨fun b ⟨n, hn⟩ => ?_⟩
  have all : ∀ k : ℕ, ∀ x : B, x ^ p ^ k = 0 → x = 0 := fun k => by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; exact key x (ih _ (by rw [← pow_mul, ← pow_succ']; exact hx))
  exact all n b (pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hn)

theorem isReduced_toricPolynomialRing (p : ℕ) [Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) :
    IsReduced (ToricPolynomialRing (ZMod p) Q c) := by
  have : UniqueSums Q :=
    UniqueSums.of_injective_addHom (Q.subtype : Q →+ (Fin r → ℤ)).toAddHom Subtype.val_injective inferInstance
  have : NoZeroDivisors (ToricPolynomialRing (ZMod p) Q c) := inferInstance
  exact isReduced_of_noZeroDivisors

theorem isReduced_of_flat_toricPolynomialRing_of_isRelativelyPerfect (p : ℕ) [Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (B : Type u)
    [CommRing B] [CharP B p] [Algebra (ToricPolynomialRing (ZMod p) Q c) B] [CharP (ToricPolynomialRing (ZMod p) Q c) p]
    (hfl : Module.Flat (ToricPolynomialRing (ZMod p) Q c) B) (hrp : IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q c) B) : IsReduced B :=
  have := isReduced_toricPolynomialRing p Q c
  isReduced_of_flat_of_isRelativelyPerfect p _ B hfl hrp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.RelativelyPerfectReduced
