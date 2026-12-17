import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.MonomialExpansionValuation
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ : Fin n → Ω} {E : ℝ≥0} {d : Fin n → Derivation k L L}

@[simp] theorem restrictedValuation_apply (x : L) : valuationOn w L x = w (x : Ω) := rfl

def GoodFrame.parameter (G : GoodFrame w L τ E d) (i : Fin n) : L := ⟨τ i, G.mem i⟩

theorem GoodFrame.exists_coordinateSystem (G : GoodFrame w L τ E d) : ApproxFrame (valuationOn w L) G.parameter E d where
  one_le := G.one_le
  le_one := G.le_one
  ge := G.ge
  dual := fun i j => by
    apply Subtype.ext
    rw [G.dual i j (G.parameter j) rfl]
    split_ifs <;> rfl
  bound := G.bound
  comm := G.comm

theorem GoodFrame.coe_monomial (G : GoodFrame w L τ E d) {p : ℕ} (a : Fin n → Fin p) :
    ((monomial G.parameter a : L) : Ω) = monomial τ a := by
  unfold monomial
  push_cast
  rfl

theorem GoodFrame.coe_generator (G : GoodFrame w L τ E d) {p : ℕ} (x : (Fin n → Fin p) → L) :
    ((∑ a, x a ^ p * monomial G.parameter a : L) : Ω) = yCoord τ x := by
  unfold yCoord
  push_cast
  simp_rw [G.coe_monomial]

theorem descFactorial_eq (D : Derivation k L L) (j : ℕ) (h : L) :
    descFactorial D j h = aeval (D.toLinearMap : Module.End k L) (∏ i ∈ Finset.range j, (X - C (i : k))) h := by
  induction j with
  | zero => simp [descFactorial]
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_comm, map_mul, Module.End.mul_apply, ← ih]
    simp [descFactorial, Algebra.algebraMap_eq_smul_one]

theorem shift_zero_comp {p : ℕ} (hS : ExistsSectionLift w p L E d) (i : Fin n) :
    HasOpNormLe (valuationOn w L) (aeval (taylorTerm d i) (node k p)) (valuationOn w L (p : L) * E ^ (4 * p)) := by
  intro h
  have := hS i h
  rw [descFactorial_eq] at this
  simpa [node, taylorTerm] using this

theorem GoodFrame.valuation_bound (G : GoodFrame w L τ E d) {p : ℕ} (hK : ExistsUniformConstant w p L τ d) :
    approxConstant (valuationOn w L) p G.parameter d := by
  intro π a h1 h2 h3 h4
  obtain ⟨h, hh⟩ := hK π a (by simpa using h1) h2 h3 h4
  exact ⟨h, by simpa using hh⟩

theorem isAlgClosedNontrivialCountableValued_of_subfield (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((valuationOn w L).comap (algebraMap k L)) := hG

theorem monomial_pow {p : ℕ} {τ₁ : Fin n → Ω} (hτ : ∀ i, τ₁ i ^ p = τ i) (a : Fin n → Fin p) :
    monomial τ₁ a ^ p = monomial τ a := by
  unfold monomial
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, hτ]

theorem valuation_le_of_small {p : ℕ} {ρ : ℝ≥0} (hE : 1 ≤ E) (hρ : ρ ^ 2 = w (p : Ω)) (hsm : E ^ constantSeq p n * ρ < 1) {j : ℕ}
    (hj : j ≤ constantSeq p n) : w (p : Ω) * E ^ j ≤ ρ := by
  calc w (p : Ω) * E ^ j = ρ * (E ^ j * ρ) := by rw [← hρ]; ring
    _ ≤ ρ * (E ^ constantSeq p n * ρ) := by
        have := pow_le_pow_right₀ hE hj
        gcongr
    _ ≤ ρ * 1 := by gcongr
    _ = ρ := mul_one ρ

theorem radius_lt_one {p : ℕ} {ρ : ℝ≥0} (hE : 1 ≤ E) (hsm : E ^ constantSeq p n * ρ < 1) : ρ < 1 :=
  lt_of_le_of_lt (le_mul_of_one_le_left zero_le (one_le_pow₀ hE)) hsm

theorem valuation_lt_of_small {p : ℕ} {ρ : ℝ≥0} (hE : 1 ≤ E) (hρ : ρ ^ 2 = w (p : Ω)) (hsm : E ^ constantSeq p n * ρ < 1) {j : ℕ}
    (hj : j ≤ constantSeq p n) : w (p : Ω) * E ^ j < 1 :=
  lt_of_le_of_lt (valuation_le_of_small hE hρ hsm hj) (radius_lt_one hE hsm)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
