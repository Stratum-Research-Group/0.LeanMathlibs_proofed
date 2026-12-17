import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace DefiningEquationQuotient

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (x : A)

theorem mem_pow_smul_top_iff (m : ℕ) (b : B) :
    b ∈ ((Ideal.span {x} : Ideal A) ^ m • (⊤ : Submodule A B)) ↔ ∃ y : B, b = algebraMap A B x ^ m * y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, by rw [Algebra.smul_def, map_pow]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, by rw [Algebra.smul_def, map_pow]⟩

theorem mem_pow_smul_top_self_iff (m : ℕ) (r : A) :
    r ∈ ((Ideal.span {x} : Ideal A) ^ m • (⊤ : Submodule A A)) ↔ r ∈ (Ideal.span {x} : Ideal A) ^ m := by
  rw [smul_eq_mul, Ideal.mul_top]

variable {x}
variable (hsurj : ∀ (m : ℕ) (b : B), ∃ r : A, ∃ y : B, b - algebraMap A B r = algebraMap A B x ^ m * y)
  (hinj : ∀ (m : ℕ) (r : A), (∃ y : B, algebraMap A B r = algebraMap A B x ^ m * y) → r ∈ Ideal.span {x} ^ m)
include hinj

theorem adicCompletionMap_injective :
    Function.Injective (AdicCompletion.map (Ideal.span {x}) (Algebra.linearMap A B)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  ext n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.val n)
  have h0 := congrArg (fun g : AdicCompletion (Ideal.span {x}) B => g.1 n) hf
  simp only [AdicCompletion.map_val_apply, AdicCompletion.val_zero_apply] at h0
  rw [← ha] at h0
  show f.1 n = (0 : AdicCompletion (Ideal.span {x}) A).1 n
  rw [← ha, AdicCompletion.val_zero_apply, Submodule.Quotient.mk_eq_zero, mem_pow_smul_top_self_iff]
  rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, mem_pow_smul_top_iff] at h0
  exact hinj n a h0

include hsurj

theorem adicCompletionMap_surjective [IsAdicComplete (Ideal.span {x}) B] :
    Function.Surjective (AdicCompletion.map (Ideal.span {x}) (Algebra.linearMap A B)) := by
  intro g
  obtain ⟨b, rfl⟩ := (AdicCompletion.of_bijective (Ideal.span {x}) B).2 g
  choose r y hry using fun n => hsurj n b
  have hc : AdicCompletion.IsAdicCauchy (Ideal.span {x}) A r := by
    intro m n hmn
    rw [SModEq.sub_mem, mem_pow_smul_top_self_iff]
    apply hinj
    refine ⟨algebraMap A B x ^ (n - m) * y n - y m, ?_⟩
    have e1 := hry m
    have e2 := hry n
    rw [map_sub]
    have : algebraMap A B x ^ n = algebraMap A B x ^ m * algebraMap A B x ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    linear_combination e2 - e1 + y n * this
  refine ⟨AdicCompletion.mk (Ideal.span {x}) A ⟨r, hc⟩, ?_⟩
  ext n
  show (Algebra.linearMap A B).reduceModIdeal _ (Submodule.Quotient.mk (r n)) = Submodule.Quotient.mk b
  rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq, mem_pow_smul_top_iff]
  exact ⟨-y n, by rw [Algebra.linearMap_apply]; linear_combination -(hry n)⟩

omit hsurj hinj in
theorem isAdicComplete_span_of_span_algebraMap (hB : IsAdicComplete (Ideal.span {algebraMap A B x}) B) :
    IsAdicComplete (Ideal.span {x}) B := by
  have e : (Ideal.span {x} : Ideal A).map (algebraMap A B) = Ideal.span {algebraMap A B x} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h1 : IsHausdorff (Ideal.span {x}) B := by
    rw [← IsHausdorff.map_algebraMap_iff (S := B), e]
    exact hB.toIsHausdorff
  have h2 : IsPrecomplete (Ideal.span {x}) B := by
    rw [← IsPrecomplete.map_algebraMap_iff (S := B), e]
    exact hB.toIsPrecomplete
  exact ⟨⟩

theorem flat_of_isAdicComplete [IsNoetherianRing A] (hB : IsAdicComplete (Ideal.span {algebraMap A B x}) B) :
    Module.Flat A B := by
  haveI := isAdicComplete_span_of_span_algebraMap hB
  let φ : AdicCompletion (Ideal.span {x}) A →ₗ[A] AdicCompletion (Ideal.span {x}) B :=
    (AdicCompletion.map (Ideal.span {x}) (Algebra.linearMap A B)).restrictScalars A
  have hφ : Function.Bijective φ := ⟨adicCompletionMap_injective hinj, adicCompletionMap_surjective hsurj hinj⟩
  let e : B ≃ₗ[A] AdicCompletion (Ideal.span {x}) A :=
    (AdicCompletion.ofLinearEquiv (Ideal.span {x}) B).trans (LinearEquiv.ofBijective φ hφ).symm
  exact Module.Flat.of_linearEquiv e

end

end DefiningEquationQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
