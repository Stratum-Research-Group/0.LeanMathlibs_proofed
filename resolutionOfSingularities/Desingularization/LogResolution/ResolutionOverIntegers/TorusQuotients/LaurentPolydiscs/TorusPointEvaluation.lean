import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MonoidAlgebra.Basic
open MvPolynomial AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin

variable {l : ℕ}

def unitMonomial {R : Type*} [CommMonoid R] (t : Fin l → Rˣ) (J : Fin l →₀ ℤ) : Rˣ := ∏ i, t i ^ J i

theorem unitMonomial_add {R : Type*} [CommMonoid R] (t : Fin l → Rˣ) (J J' : Fin l →₀ ℤ) :
    unitMonomial t (J + J') = unitMonomial t J * unitMonomial t J' := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero {R : Type*} [CommMonoid R] (t : Fin l → Rˣ) : unitMonomial t 0 = 1 := by
  simp [unitMonomial]

theorem unitMonomial_single {R : Type*} [CommMonoid R] (t : Fin l → Rˣ) (i : Fin l) (n : ℤ) :
    unitMonomial t (Finsupp.single i n) = t i ^ n := by
  rw [unitMonomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, zpow_zero]
  · simp

theorem unitMonomial_neg {R : Type*} [CommMonoid R] (t : Fin l → Rˣ) (J : Fin l →₀ ℤ) :
    unitMonomial t (-J) = (unitMonomial t J)⁻¹ := by
  simp [unitMonomial, zpow_neg, Finset.prod_inv_distrib]

noncomputable def character {R : Type*} [CommRing R] (t : Fin l → Rˣ) : Multiplicative (Fin l →₀ ℤ) →* R where
  toFun J := ((unitMonomial t (Multiplicative.toAdd J) : Rˣ) : R)
  map_one' := by simp [unitMonomial_zero]
  map_mul' a b := by simp [toAdd_mul, unitMonomial_add]

abbrev LaurentPolynomialRing (κ : Type*) [Field κ] (l : ℕ) := AddMonoidAlgebra κ (Fin l →₀ ℤ)

variable {κ : Type*} [Field κ]

noncomputable def evalTorusPoint (t : Fin l → κˣ) : LaurentPolynomialRing κ l →ₐ[κ] κ :=
  AddMonoidAlgebra.lift κ κ (Fin l →₀ ℤ) (character t)

theorem evalTorusPoint_single (t : Fin l → κˣ) (J : Fin l →₀ ℤ) (c : κ) :
    evalTorusPoint t (single J c) = c * (unitMonomial t J : κ) := by
  simp [evalTorusPoint, character, lift_single, smul_eq_mul]

noncomputable def ofPolynomialInvVars : MvPolynomial (Fin l ⊕ Fin l) κ →ₐ[κ] LaurentPolynomialRing κ l :=
  aeval fun o => match o with
    | Sum.inl i => single (Finsupp.single i 1) 1
    | Sum.inr i => single (Finsupp.single i (-1)) 1

theorem single_one_mem_range_ofPolynomialInvVars (J : Fin l →₀ ℤ) : (single J 1 : LaurentPolynomialRing κ l) ∈ (ofPolynomialInvVars (κ := κ)).range := by
  induction J using Finsupp.induction with
  | zero => exact Subalgebra.one_mem _
  | single_add i n J _ _ ih =>
    have hs : (single (Finsupp.single i n + J) 1 : LaurentPolynomialRing κ l) =
        (single (Finsupp.single i n) 1 : LaurentPolynomialRing κ l) * single J 1 := by
      rw [single_mul_single, mul_one]
    rw [hs]
    refine Subalgebra.mul_mem _ ?_ ih
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · have : (single (Finsupp.single i (m : ℤ)) 1 : LaurentPolynomialRing κ l) =
          (single (Finsupp.single i 1) 1 : LaurentPolynomialRing κ l) ^ m := by
        rw [single_pow, one_pow, Finsupp.smul_single]; simp
      rw [this]
      exact Subalgebra.pow_mem _ (by rw [AlgHom.mem_range]; exact ⟨X (Sum.inl i), by simp [ofPolynomialInvVars]⟩) _
    · have : (single (Finsupp.single i (-(m : ℤ))) 1 : LaurentPolynomialRing κ l) =
          (single (Finsupp.single i (-1)) 1 : LaurentPolynomialRing κ l) ^ m := by
        rw [single_pow, one_pow, Finsupp.smul_single]; simp
      rw [this]
      exact Subalgebra.pow_mem _ (by rw [AlgHom.mem_range]; exact ⟨X (Sum.inr i), by simp [ofPolynomialInvVars]⟩) _

theorem ofPolynomialInvVars_surjective : Function.Surjective (ofPolynomialInvVars (κ := κ) (l := l)) := by
  intro P
  have : P ∈ (ofPolynomialInvVars (κ := κ) (l := l)).range := by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => exact Subalgebra.zero_mem _
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | single J c =>
      have : (single J c : LaurentPolynomialRing κ l) = c • (single J 1 : LaurentPolynomialRing κ l) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Subalgebra.smul_mem _ (single_one_mem_range_ofPolynomialInvVars J) c
  exact this

def torusPointCoords (t : Fin l → κˣ) : Fin l ⊕ Fin l → κ := fun o => match o with
  | Sum.inl i => (t i : κ)
  | Sum.inr i => ((t i)⁻¹ : κˣ)

theorem evalTorusPoint_comp_ofPolynomialInvVars (t : Fin l → κˣ) : (evalTorusPoint t).comp ofPolynomialInvVars = aeval (torusPointCoords t) := by
  apply MvPolynomial.algHom_ext
  rintro (i | i) <;> simp [ofPolynomialInvVars, torusPointCoords, evalTorusPoint_single, unitMonomial_single, unitMonomial_neg]

theorem eq_top_of_forall_exists_evalTorusPoint_ne_zero [IsAlgClosed κ] (I : Ideal (LaurentPolynomialRing κ l)) (h : ∀ t : Fin l → κˣ, ∃ a ∈ I, evalTorusPoint t a ≠ 0) :
    I = ⊤ := by
  set c := I.comap (ofPolynomialInvVars (κ := κ) (l := l)) with hc
  have hz : zeroLocus κ c = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_zeroLocus_iff] at hx
    have hu : ∀ i, x (Sum.inl i) * x (Sum.inr i) = 1 := by
      intro i
      have h1 := hx (X (Sum.inl i) * X (Sum.inr i) - 1) (by
        rw [hc, Ideal.mem_comap]
        simp [ofPolynomialInvVars, single_mul_single]
        rw [← AddMonoidAlgebra.one_def, sub_self]
        exact I.zero_mem)
      simpa [sub_eq_zero] using h1
    let t : Fin l → κˣ := fun i => ⟨x (Sum.inl i), x (Sum.inr i), hu i, by rw [mul_comm]; exact hu i⟩
    obtain ⟨a, ha, hne⟩ := h t
    obtain ⟨g, rfl⟩ := ofPolynomialInvVars_surjective a
    apply hne
    have hxt : x = torusPointCoords t := by
      funext o
      rcases o with i | i
      · rfl
      · show x (Sum.inr i) = (((t i)⁻¹ : κˣ) : κ)
        rw [Units.val_inv_eq_inv_val]
        exact (eq_inv_of_mul_eq_one_right (hu i))
    rw [← AlgHom.comp_apply, evalTorusPoint_comp_ofPolynomialInvVars t, ← hxt]
    exact hx g (by rw [hc, Ideal.mem_comap]; exact ha)
  have h1 : (1 : MvPolynomial (Fin l ⊕ Fin l) κ) ∈ c := by
    have := vanishingIdeal_zeroLocus_eq_radical (K := κ) c
    rw [hz, vanishingIdeal_empty] at this
    have h1r : (1 : MvPolynomial (Fin l ⊕ Fin l) κ) ∈ c.radical := this ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := h1r
    simpa using hn
  rw [Ideal.eq_top_iff_one]
  simpa using (Ideal.mem_comap.mp h1)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
