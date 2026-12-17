import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.VanishingOfAllDerivations
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.ThetaDerivation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis MvPowerSeries

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ : Fin n → Ω} {E : ℝ≥0} {d : Fin n → Derivation k L L}

theorem descPochhammer_comm (D : Derivation k L L) (j : ℕ) (h : L) : descFactorial D j (D h) = D (descFactorial D j h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : D ((j : L) * descFactorial D j h) = (j : L) * D (descFactorial D j h) := by
      rw [D.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
    rw [descFactorial, descFactorial, ih, map_sub, h1]

theorem coeff_factorial [CharZero k] (G : GoodBasisData w L τ E d)
    (θ : L →ₐ[k] MvPowerSeries (Fin n) L) (hθ : IsTaylorExpansion L τ θ) (i : Fin n) (j : ℕ) (h : L) :
    (j.factorial : L) * coeff (Finsupp.single i j) (θ h) = descFactorial (d i) j h := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  induction j generalizing h with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply, hθ.1]
    rfl
  | succ j ih =>
    have h1 := (isGood G).coeff_recursion θ (fun i => hθ.2 i (parameterOfField G i) rfl) i h j
    have h2 := ih (d i h)
    rw [h1, descPochhammer_comm] at h2
    rw [descFactorial, ← h2, ← ih h, Nat.factorial_succ]
    push_cast; ring

theorem natCast_le_one (w : Valuation Ω ℝ≥0) (m : ℕ) : w (m : Ω) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ]; exact w.map_add_le ih (by simp)

theorem derivations_vanish [CharZero k] {p : ℕ} (hp : 0 < p) (G : GoodBasisData w L τ E d)
    (hF : ExistsGlobalSectionLift w L τ E) : ExistsSectionLift w p L E d := by
  obtain ⟨θ, hθ, hb⟩ := hF
  intro i h
  rw [← coeff_factorial G θ hθ i p h]
  have h1 := hb (Finsupp.single i p) h
  rw [Finsupp.degree_single] at h1
  have h2 : w ((p.factorial : L) : Ω) ≤ w (p : Ω) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.factorial_succ]
    push_cast
    rw [map_mul]
    have := natCast_le_one w q.factorial
    calc w ((q : Ω) + 1) * w (q.factorial : Ω) ≤ w ((q : Ω) + 1) * 1 := by gcongr
      _ = w ((q : Ω) + 1) := mul_one _
  rw [MulMemClass.coe_mul, map_mul, mul_assoc]
  exact mul_le_mul' h2 h1

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
