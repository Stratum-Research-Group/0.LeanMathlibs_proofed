import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
import Mathlib.LinearAlgebra.Basis.VectorSpace
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin

variable {l : ℕ} {κ : Type*} [Field κ]

structure GradedCoeffGroups (κ : Type*) [Field κ] (l : ℕ) where
  A : (Fin l →₀ ℤ) → Set κ
  zero : ∀ d, (0 : κ) ∈ A d
  add : ∀ d x y, x ∈ A d → y ∈ A d → x + y ∈ A d
  neg : ∀ d x, x ∈ A d → -x ∈ A d
  mul : ∀ d e x y, x ∈ A d → y ∈ A e → x * y ∈ A (d + e)
  one : (1 : κ) ∈ A 0

variable (C : GradedCoeffGroups κ l)

def CoeffsMem (P : LaurentPolynomialRing κ l) : Prop := ∀ d, P.coeff d ∈ C.A d

theorem coeffsMem_zero : CoeffsMem C 0 := fun d => by simpa using C.zero d

theorem coeffsMem_add {P Q : LaurentPolynomialRing κ l} (hP : CoeffsMem C P) (hQ : CoeffsMem C Q) : CoeffsMem C (P + Q) := fun d => by
  rw [coeff_add, Finsupp.add_apply]
  exact C.add d _ _ (hP d) (hQ d)

theorem coeffsMem_single {d : Fin l →₀ ℤ} {x : κ} (hx : x ∈ C.A d) : CoeffsMem C (single d x) := fun d' => by
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hx
  · exact C.zero d'

theorem coeffsMem_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomialRing κ l) (h : ∀ i ∈ s, CoeffsMem C (f i)) :
    CoeffsMem C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsMem_zero C
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffsMem_add C (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffsMem_mul {P Q : LaurentPolynomialRing κ l} (hP : CoeffsMem C P) (hQ : CoeffsMem C Q) : CoeffsMem C (P * Q) := by
  have eP := sum_coeff_single P
  have eQ := sum_coeff_single Q
  rw [← eP, ← eQ, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine coeffsMem_sum C _ _ fun d _ => ?_
  rw [Finset.mul_sum]
  refine coeffsMem_sum C _ _ fun e _ => ?_
  rw [single_mul_single]
  exact coeffsMem_single C (C.mul _ _ _ _ (hP d) (hQ e))

def ratioSubfield : Subfield κ where
  carrier := {x | ∃ e μ μ', μ ∈ C.A e ∧ μ' ∈ C.A e ∧ μ' ≠ 0 ∧ x = μ / μ'}
  mul_mem' := by
    rintro _ _ ⟨e, μ, μ', h1, h2, h3, rfl⟩ ⟨e', ν, ν', h1', h2', h3', rfl⟩
    exact ⟨e + e', μ * ν, μ' * ν', C.mul _ _ _ _ h1 h1', C.mul _ _ _ _ h2 h2', mul_ne_zero h3 h3',
      div_mul_div_comm _ _ _ _⟩
  one_mem' := ⟨0, 1, 1, C.one, C.one, one_ne_zero, (div_one 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨e, μ, μ', h1, h2, h3, rfl⟩ ⟨e', ν, ν', h1', h2', h3', rfl⟩
    exact ⟨e + e', μ * ν' + μ' * ν, μ' * ν', C.add _ _ _ (C.mul _ _ _ _ h1 h2') (C.mul _ _ _ _ h2 h1'),
      C.mul _ _ _ _ h2 h2', mul_ne_zero h3 h3', div_add_div _ _ h3 h3'⟩
  zero_mem' := ⟨0, 0, 1, C.zero 0, C.one, one_ne_zero, (zero_div 1).symm⟩
  neg_mem' := by
    rintro _ ⟨e, μ, μ', h1, h2, h3, rfl⟩
    exact ⟨e, -μ, μ', C.neg _ _ h1, h2, h3, (neg_div _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨e, μ, μ', h1, h2, h3, rfl⟩
    by_cases hμ : μ = 0
    · exact ⟨0, 0, 1, C.zero 0, C.one, one_ne_zero, by simp [hμ]⟩
    · exact ⟨e, μ', μ, h2, h1, hμ, inv_div _ _⟩

theorem div_mem_ratioSubfield {e : Fin l →₀ ℤ} {μ μ' : κ} (h1 : μ ∈ C.A e) (h2 : μ' ∈ C.A e) (h3 : μ' ≠ 0) :
    μ / μ' ∈ ratioSubfield C := ⟨e, μ, μ', h1, h2, h3, rfl⟩

theorem exists_linear_projection_ratioSubfield : ∃ φ : κ → κ, (∀ x y, φ (x + y) = φ x + φ y) ∧
    (∀ k ∈ ratioSubfield C, ∀ x, φ (k * x) = k * φ x) ∧
    (∀ x, φ x ∈ ratioSubfield C) ∧ (∀ k ∈ ratioSubfield C, φ k = k) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (ratioSubfield C) κ)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective (ratioSubfield C) κ))
  refine ⟨fun x => ((g x : ratioSubfield C) : κ), fun x y => by simp, fun k hk x => ?_,
    fun x => (g x).2, fun k hk => ?_⟩
  · have : k * x = (⟨k, hk⟩ : ratioSubfield C) • x := rfl
    show ((g (k * x) : ratioSubfield C) : κ) = k * ((g x : ratioSubfield C) : κ)
    rw [this, map_smul]
    rfl
  · have := LinearMap.congr_fun hg ⟨k, hk⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
      LinearMap.id_apply] at this
    exact congrArg Subtype.val this

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
