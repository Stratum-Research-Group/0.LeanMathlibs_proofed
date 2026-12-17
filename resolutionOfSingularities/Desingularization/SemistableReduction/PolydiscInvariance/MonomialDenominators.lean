import Desingularization.SemistableReduction.PolydiscInvariance.LocalMonomializationOfIsometricEmbedding
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def powerDenominators (S : Subalgebra k K) (b : K) (hb : b ∈ S) : Subalgebra k K where
  carrier := {f | ∃ m : ℕ, b ^ m * f ∈ S}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have : b ^ (m + m') * (x * y) = (b ^ m * x) * (b ^ m' * y) := by ring
    rw [this]; exact S.mul_mem hm hm'
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have : b ^ (m + m') * (x + y) = b ^ m' * (b ^ m * x) + b ^ m * (b ^ m' * y) := by ring
    rw [this]
    exact S.add_mem (S.mul_mem (S.pow_mem hb _) hm) (S.mul_mem (S.pow_mem hb _) hm')
  algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, one_mul]; exact S.algebraMap_mem r⟩

theorem exists_common_denominator (S : Subalgebra k K) (hS : SpansFractionField S) (s : Finset K) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ g ∈ s, b * g ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert x s _ ih =>
    obtain ⟨b, hb, hb0, hbs⟩ := ih
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hS x
    refine ⟨b * q, S.mul_mem hb hq, mul_ne_zero hb0 hq0, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · have : b * q * (p / q) = b * p := by field_simp
      rw [this]; exact S.mul_mem hb hp
    · have : b * q * g = q * (b * g) := by ring
      rw [this]; exact S.mul_mem hq (hbs g hg)

theorem exists_pow_mul_mem_of_fg (A S : Subalgebra k K) (hA : A.FG) (hS : SpansFractionField S) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := by
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨b, hb, hb0, hbs⟩ := exists_common_denominator S hS s
  refine ⟨b, hb, hb0, fun f hf => ?_⟩
  have hle : Algebra.adjoin k (s : Set K) ≤ powerDenominators S b hb :=
    Algebra.adjoin_le fun g hg => ⟨1, by rw [pow_one]; exact hbs g hg⟩
  exact hle hf

variable {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem isMonomial_mul (C : LogCoordinateSystem η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨a, ha1, ha2, ha3⟩ := hf
  obtain ⟨b, hb1, hb2, hb3⟩ := hg
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hprod : (∏ i, C.x i ^ (a i + b i)) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _
  have hPa : (∏ i, C.x i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have hPb : (∏ i, C.x i ^ b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  have he : f * g / ∏ i, C.x i ^ (a + b) i = (f / ∏ i, C.x i ^ a i) * (g / ∏ i, C.x i ^ b i) := by
    simp only [Pi.add_apply]; rw [hprod]; field_simp
  refine ⟨a + b, ?_, ?_, ?_⟩ <;> rw [he]
  · exact C.R.mul_mem ha1 hb1
  · exact mul_ne_zero ha2 hb2
  · rw [mul_inv]; exact C.R.mul_mem ha3 hb3

theorem isMonomial_pow (C : LogCoordinateSystem η) {f : K} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [pow_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one]
    exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩
  | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf

theorem hasMonomialDenominators_of_pow_mul_mem (C : LogCoordinateSystem η) {A S : Subalgebra k K} (hA : C.HasMonomialDenominators A) (hSR : S ≤ C.R) {b : K} (hb : b ∈ S)
    (hbM : C.IsMonomial b) (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) : C.HasMonomialDenominators S := by
  refine ⟨hSR, fun f hf => ?_⟩
  obtain ⟨c, hc, hcM, hfc⟩ := hA.2 f hf
  obtain ⟨m₁, hm₁⟩ := hbA c hc
  obtain ⟨m₂, hm₂⟩ := hbA _ hfc
  have hup : ∀ {x : K} {m : ℕ}, b ^ m * x ∈ S → ∀ m', m ≤ m' → b ^ m' * x ∈ S := by
    intro x m hx m' hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, mul_comm (b ^ m), mul_assoc]; exact S.mul_mem (S.pow_mem hb _) hx
  refine ⟨b ^ (m₁ + m₂) * c, hup hm₁ _ (Nat.le_add_right _ _), isMonomial_mul C (isMonomial_pow C hbM _) hcM, ?_⟩
  have : f * (b ^ (m₁ + m₂) * c) = b ^ (m₁ + m₂) * (f * c) := by ring
  rw [this]; exact hup hm₂ _ (Nat.le_add_left _ _)

end Desingularization.SemistableReduction.CubeTranslations.TorusInvariantFamilies
