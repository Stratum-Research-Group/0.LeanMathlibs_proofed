import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EvalMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {r : ℕ}
  {Q' : AddSubmonoid (Fin r → ℤ)}
  {W : Type u} [CommRing W] (θ : A →+* W) (χ : Multiplicative Q' →* W)

noncomputable def monoidAlgebraLift : AddMonoidAlgebra A Q' →+* W :=
  AddMonoidAlgebra.liftNCRingHom θ χ (fun _ _ => Commute.all _ _)

theorem monoidAlgebraLift_single (q : Q') (a : A) : monoidAlgebraLift θ χ (AddMonoidAlgebra.single q a) = θ a * χ (Multiplicative.ofAdd q) := by
  simp [monoidAlgebraLift, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

theorem monoidAlgebraLift_eq_sum (f : AddMonoidAlgebra A Q') :
    monoidAlgebraLift θ χ f = ∑ q ∈ f.coeff.support, θ (f.coeff q) * χ (Multiplicative.ofAdd q) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun q _ => monoidAlgebraLift_single θ χ q (f.coeff q))

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def contractIdeal {A A' : Subalgebra k K} (hAA' : A ≤ A') (P' : Ideal A') : Ideal A :=
  Ideal.comap (Subalgebra.inclusion hAA') P'

theorem contractIdeal_isPrime {A A' : Subalgebra k K} (hAA' : A ≤ A') {P' : Ideal A'} (hP' : P'.IsPrime) :
    (contractIdeal hAA' P').IsPrime := Ideal.comap_isPrime _ _

theorem mem_contractIdeal_iff {A A' : Subalgebra k K} (hAA' : A ≤ A') {P' : Ideal A'} (hP' : P'.IsPrime) (a : A) :
    a ∈ contractIdeal hAA' P' ↔ ¬ IsUnitIn (localizationAt A' P') (a : K) := by
  have := isUnitIn_localizationAt_iff hP' (Subalgebra.inclusion hAA' a)
  simp only [Subalgebra.coe_inclusion] at this
  rw [this, not_not]; rfl

theorem localizationAt_le_of_inv_mem {A B : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) (hAB : A ≤ B)
    (hinv : ∀ b : A, b ∉ P → (b : K)⁻¹ ∈ B) : localizationAt A P ≤ B := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAB hx
  · exact hinv b hb

def monomialMaxIdeal (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Ideal R where
  carrier := {x | (x : K) ∈ nonunitMonomialIdeal R e Q}
  add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *; exact add_mem_spanIn hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero]; exact zero_mem_spanIn
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at *; exact mul_mem_spanIn c.2 hx

theorem mem_monomialMaxIdeal_iff {R : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} (x : R) :
    x ∈ monomialMaxIdeal R e Q ↔ (x : K) ∈ nonunitMonomialIdeal R e Q := Iff.rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
