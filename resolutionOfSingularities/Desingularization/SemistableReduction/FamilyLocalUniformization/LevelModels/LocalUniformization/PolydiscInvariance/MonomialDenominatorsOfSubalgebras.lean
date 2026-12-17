import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.MonomialLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def awaySubalgebra (S : Subalgebra vk.integer K) (b : K) (hb : b ∈ S) : Subalgebra vk.integer K where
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

theorem exists_common_denominator (S : Subalgebra vk.integer K) (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra S) (s : Finset K) :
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

theorem exists_pow_denominator_of_fg (A S : Subalgebra vk.integer K) (hA : A.FG) (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra S) :
    ∃ b ∈ S, b ≠ 0 ∧ ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S := by
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨b, hb, hb0, hbs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.exists_common_denominator S hS s
  refine ⟨b, hb, hb0, fun f hf => ?_⟩
  have hle : Algebra.adjoin vk.integer (s : Set K) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.awaySubalgebra S b hb :=
    Algebra.adjoin_le fun g hg => ⟨1, by rw [pow_one]; exact hbs g hg⟩
  exact hle hf

variable {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K}

theorem isMonomial_mul (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨γ, a, a', hγ, hu⟩ := hf
  obtain ⟨δ, b, b', hδ, hv⟩ := hg
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hx' : ∀ j, C.x' j ≠ 0 := fun j => (C.x'unit j).2.1
  have he : f * g / (algebraMap k K (γ * δ) * (∏ i, C.x i ^ (a + b) i) * ∏ j, C.x' j ^ (a' + b') j) =
      (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ a' j)) *
      (g / (algebraMap k K δ * (∏ i, C.x i ^ b i) * ∏ j, C.x' j ^ b' j)) := by
    have h1 : (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _
    have h2 : (∏ j, C.x' j ^ (a' + b') j) = (∏ j, C.x' j ^ a' j) * ∏ j, C.x' j ^ b' j := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hx' j) _ _
    rw [h1, h2, map_mul, div_mul_div_comm]
    congr 1; ring
  refine ⟨γ * δ, a + b, a' + b', mul_ne_zero hγ hδ, ?_⟩
  rw [he]
  exact ⟨C.R.mul_mem hu.1 hv.1, mul_ne_zero hu.2.1 hv.2.1, by rw [mul_inv]; exact C.R.mul_mem hu.2.2 hv.2.2⟩

theorem isMonomial_pow (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) {f : K} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero =>
    refine ⟨1, 0, 0, one_ne_zero, ?_⟩
    simp only [pow_zero, map_one, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, div_one]
    exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩
  | succ m ih => rw [pow_succ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.isMonomial_mul C ih hf

theorem hasMonomialDenominators_of_monomial_denominator (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η) {A S : Subalgebra vk.integer K} (hA : C.HasMonomialDenominators A) (hSR : S ≤ C.R) {b : K} (hb : b ∈ S)
    (hbM : C.IsMonomial b) (hbA : ∀ f ∈ A, ∃ m : ℕ, b ^ m * f ∈ S) : C.HasMonomialDenominators S := by
  refine ⟨hSR, fun f hf => ?_⟩
  obtain ⟨c, hc, hcM, hfc⟩ := hA.2 f hf
  obtain ⟨m₁, hm₁⟩ := hbA c hc
  obtain ⟨m₂, hm₂⟩ := hbA _ hfc
  have hup : ∀ {x : K} {m : ℕ}, b ^ m * x ∈ S → ∀ m', m ≤ m' → b ^ m' * x ∈ S := by
    intro x m hx m' hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, mul_comm (b ^ m), mul_assoc]; exact S.mul_mem (S.pow_mem hb _) hx
  refine ⟨b ^ (m₁ + m₂) * c, hup hm₁ _ (Nat.le_add_right _ _), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.isMonomial_mul C (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.isMonomial_pow C hbM _) hcM, ?_⟩
  have : f * (b ^ (m₁ + m₂) * c) = b ^ (m₁ + m₂) * (f * c) := by ring
  rw [this]; exact hup hm₂ _ (Nat.le_add_left _ _)

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding
