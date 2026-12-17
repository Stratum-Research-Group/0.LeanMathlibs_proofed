import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPolynomialModNat
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricCompletedBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {R : Type*} [CommRing R] (x : R)

noncomputable def toAdicCompletionQuotPow (n : ℕ) :
    R →+* AdicCompletion (Ideal.span {x}) R ⧸ Ideal.span {(algebraMap R (AdicCompletion (Ideal.span {x}) R) x) ^ n} :=
  (Ideal.Quotient.mk _).comp (algebraMap R _)

theorem map_span_pow (n : ℕ) : ((Ideal.span {x}).map (algebraMap R (AdicCompletion (Ideal.span {x}) R))) ^ n =
    Ideal.span {(algebraMap R (AdicCompletion (Ideal.span {x}) R) x) ^ n} := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]

theorem toAdicCompletionQuotPow_surjective (n : ℕ) : Function.Surjective (toAdicCompletionQuotPow x n) := by
  intro z
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {x}) R n s')
  refine ⟨r, ?_⟩
  have h := FrobeniusIdealRefinement.sub_algebraMap_mem_of_eval_eq (Ideal.span {x}) (Submodule.fg_span_singleton x) s' r hr.symm
  rw [map_span_pow] at h
  exact (Ideal.Quotient.eq.mpr h).symm

theorem mem_span_pow_of_toAdicCompletionQuotPow_eq_zero (n : ℕ) (r : R) (h : toAdicCompletionQuotPow x n r = 0) : r ∈ Ideal.span {x ^ n} := by
  have h1 : algebraMap R (AdicCompletion (Ideal.span {x}) R) r ∈
      ((Ideal.span {x}).map (algebraMap R (AdicCompletion (Ideal.span {x}) R))) ^ n := by
    rw [map_span_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have h2 := FrobeniusIdealRefinement.eval_eq_zero_of_mem_map_pow (Ideal.span {x}) (Submodule.fg_span_singleton x) _ h1
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, Submodule.mkQ_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Submodule.Quotient.mk_eq_zero] at h2
  rw [← Ideal.span_singleton_pow]
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h2

end

section

def frobeniusSpan {A : Type*} [CommRing A] (FA : A →+* A) (s : Set A) : AddSubmonoid A :=
  AddSubmonoid.closure {z | ∃ α : A, ∃ t ∈ s, z = FA α * t}

theorem mul_mem_frobeniusSpan {A : Type*} [CommRing A] (FA : A →+* A) (s : Set A) (β z : A) (hz : z ∈ frobeniusSpan FA s) :
    FA β * z ∈ frobeniusSpan FA s := by
  refine AddSubmonoid.closure_induction (motive := fun z _ => FA β * z ∈ frobeniusSpan FA s) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [mul_add]; exact add_mem hx hy) hz
  rintro _ ⟨α, t, ht, rfl⟩
  exact AddSubmonoid.subset_closure ⟨β * α, t, ht, by rw [map_mul, mul_assoc]⟩

theorem exists_finset_mem_frobeniusSpan_of_finite {A : Type*} [CommRing A] (FA : A →+* A) (hA : FA.Finite) :
    ∃ s : Finset A, ∀ a : A, a ∈ frobeniusSpan FA (s : Set A) := by
  obtain ⟨s, hs⟩ := hA.1
  refine ⟨s, fun a => ?_⟩
  have hs' := (@Submodule.eq_top_iff' A A _ _ (RingHom.toAlgebra FA).toModule _).1 hs a
  exact @Submodule.span_induction A A _ _ (RingHom.toAlgebra FA).toModule (s : Set A)
    (fun a _ => a ∈ frobeniusSpan FA (s : Set A))
    (fun t ht => AddSubmonoid.subset_closure ⟨1, t, ht, by rw [map_one, one_mul]⟩) (zero_mem _)
    (fun x y _ _ hx hy => add_mem hx hy) (fun α x _ hx => mul_mem_frobeniusSpan FA _ α x hx) a hs'

theorem finite_of_forall_mem_frobeniusSpan {C : Type*} [CommRing C] (FC : C →+* C) (s : Finset C)
    (h : ∀ z : C, z ∈ frobeniusSpan FC (s : Set C)) : FC.Finite := by
  refine @Module.Finite.of_fg_top C C _ _ (RingHom.toAlgebra FC).toModule ⟨s, ?_⟩
  refine (@Submodule.eq_top_iff' C C _ _ (RingHom.toAlgebra FC).toModule _).2 fun z => ?_
  refine AddSubmonoid.closure_induction
    (motive := fun z _ => z ∈ @Submodule.span C C _ _ (RingHom.toAlgebra FC).toModule (s : Set C)) ?_ (zero_mem _)
    (fun x y _ _ hx hy => add_mem hx hy) (h z)
  rintro _ ⟨γ, t, ht, rfl⟩
  exact (@Submodule.span C C _ _ (RingHom.toAlgebra FC).toModule (s : Set C)).smul_mem γ
    ((@Submodule.subset_span C C _ _ (RingHom.toAlgebra FC).toModule (s : Set C)) ht)

theorem frobenius_finite_of_mem_closure_mul {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {p : ℕ}
    (FA : A →+* A) (hFA : ∀ x, FA x = x ^ p) (hA : FA.Finite)
    (FB : B →+* B) (hFB : ∀ x, FB x = x ^ p) (hB : FB.Finite)
    (FC : C →+* C) (hFC : ∀ x, FC x = x ^ p) (u : A →+* C) (v : B →+* C)
    (hgen : ∀ z : C, z ∈ AddSubmonoid.closure (Set.range fun ab : A × B => u ab.1 * v ab.2)) : FC.Finite := by
  classical
  obtain ⟨sA, hsA⟩ := exists_finset_mem_frobeniusSpan_of_finite FA hA
  obtain ⟨sB, hsB⟩ := exists_finset_mem_frobeniusSpan_of_finite FB hB
  let sC : Finset C := Finset.image (fun ab : A × B => u ab.1 * v ab.2) (sA ×ˢ sB)
  have hu : ∀ α, u (FA α) = FC (u α) := fun α => by rw [hFA, map_pow, hFC]
  have hv : ∀ β, v (FB β) = FC (v β) := fun β => by rw [hFB, map_pow, hFC]
  have h1 : ∀ a ∈ sA, ∀ b : B, u a * v b ∈ frobeniusSpan FC (sC : Set C) := by
    intro a ha b
    refine AddSubmonoid.closure_induction (motive := fun b _ => u a * v b ∈ frobeniusSpan FC (sC : Set C)) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, mul_add]; exact add_mem hx hy) (hsB b)
    rintro _ ⟨β, t, ht, rfl⟩
    rw [map_mul, hv, mul_left_comm]
    exact mul_mem_frobeniusSpan FC _ _ _ (AddSubmonoid.subset_closure ⟨1, _, Finset.mem_coe.2
      (Finset.mem_image.2 ⟨(a, t), Finset.mem_product.2 ⟨ha, ht⟩, rfl⟩), by rw [map_one, one_mul]⟩)
  have h2 : ∀ (a : A) (b : B), u a * v b ∈ frobeniusSpan FC (sC : Set C) := by
    intro a b
    refine AddSubmonoid.closure_induction (motive := fun a _ => u a * v b ∈ frobeniusSpan FC (sC : Set C)) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, add_mul]; exact add_mem hx hy) (hsA a)
    rintro _ ⟨α, t, ht, rfl⟩
    rw [map_mul, hu, mul_assoc]
    exact mul_mem_frobeniusSpan FC _ _ _ (h1 t ht b)
  refine finite_of_forall_mem_frobeniusSpan FC sC fun z => ?_
  refine AddSubmonoid.closure_induction (motive := fun z _ => z ∈ frobeniusSpan FC (sC : Set C)) ?_ (zero_mem _)
    (fun x y _ _ hx hy => add_mem hx hy) (hgen z)
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact h2 a b

theorem exists_frobenius_finite_toricPolynomialRing {p r : ℕ} (hp : p.Prime) (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (hQ : IsToric Q) :
    ∃ F : ToricPolynomialRing (ZMod p) Q c →+* ToricPolynomialRing (ZMod p) Q c, (∀ x, F x = x ^ p) ∧ F.Finite := by
  have : Fact p.Prime := ⟨hp⟩
  have := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q c
  refine ⟨frobenius _ p, fun x => frobenius_def _ x, ?_⟩
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  refine ⟨fun x => ?_, ToricRelativeFrobenius.frobenius_toricPolynomialRing_finiteType Q c hQ⟩
  refine ⟨Polynomial.X ^ p - Polynomial.C x, Polynomial.monic_X_pow_sub_C x hp.ne_zero, ?_⟩
  simp [Polynomial.eval₂_sub, frobenius_def]

end

end ToricCompletedBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
