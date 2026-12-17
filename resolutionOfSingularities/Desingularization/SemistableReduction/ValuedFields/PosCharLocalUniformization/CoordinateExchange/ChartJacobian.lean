import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.SeparatingBasis
import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {Ω : Type*} [Field Ω]

theorem eval_aeval_three_variables (g : Fin 3 → MvPolynomial (Fin 3) Ω) (y : Fin 3 → Ω) (F : MvPolynomial (Fin 3) Ω) :
    MvPolynomial.eval y (MvPolynomial.aeval g F) = MvPolynomial.eval (fun n => MvPolynomial.eval y (g n)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem pderiv_aeval_three_variables (g : Fin 3 → MvPolynomial (Fin 3) Ω) (F : MvPolynomial (Fin 3) Ω) (j : Fin 3) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g F) =
      ∑ m, MvPolynomial.aeval g (MvPolynomial.pderiv m F) * MvPolynomial.pderiv j (g m) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp, MvPolynomial.pderiv_X,
      Fin.sum_univ_three]
    fin_cases n <;> simp <;> ring

noncomputable def chartParameterMap (U : Fin 3 → MvPolynomial (Fin 3) Ω) (y : Fin 3 → Ω) : Ω :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.eval y (MvPolynomial.pderiv j (U i)))

theorem det_jacobian_aeval_three (U : Fin 3 → MvPolynomial (Fin 3) Ω) (b0 b2 s0 s2 : Ω) (y : Fin 3 → Ω) :
    chartParameterMap (fun m => MvPolynomial.aeval ![MvPolynomial.C b0 + MvPolynomial.C s0 * MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.C b2 + MvPolynomial.C s2 * MvPolynomial.X 2] (U m)) y =
      s0 * s2 * chartParameterMap U ![b0 + s0 * y 0, y 1, b2 + s2 * y 2] := by
  have hg : (fun n => MvPolynomial.eval y (![MvPolynomial.C b0 + MvPolynomial.C s0 * MvPolynomial.X 0, MvPolynomial.X 1,
      MvPolynomial.C b2 + MvPolynomial.C s2 * MvPolynomial.X 2] n)) = ![b0 + s0 * y 0, y 1, b2 + s2 * y 2] := by
    funext n; fin_cases n <;> simp
  simp only [chartParameterMap, Matrix.det_fin_three, Matrix.of_apply, pderiv_aeval_three_variables, Fin.sum_univ_three, map_add, map_mul,
    eval_aeval_three_variables, hg]
  simp [MvPolynomial.pderiv_X]
  ring

theorem aeval_sub_eq {R : Type*} [CommRing R] [Algebra R Ω] {ι : Type*} (g : Fin 3 → MvPolynomial (Fin 3) Ω)
    (φ : ι → MvPolynomial (Fin 3) Ω) (Xv : MvPolynomial (Fin 3) Ω) (H : (MvPolynomial ι R)[X]) :
    MvPolynomial.aeval g (chartSubring φ Xv H) = chartSubring (fun j => MvPolynomial.aeval g (φ j)) (MvPolynomial.aeval g Xv) H := by
  have : (MvPolynomial.aeval (R := Ω) g).toRingHom.comp (chartSubring (R := R) φ Xv) =
      chartSubring (fun j => MvPolynomial.aeval g (φ j)) (MvPolynomial.aeval g Xv) := by
    apply Polynomial.ringHom_ext
    · intro c
      induction c using MvPolynomial.induction_on with
      | C a => simp [chartSubring]
      | add p q hp hq => simp only [Polynomial.C_add, map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p j hp => simp only [Polynomial.C_mul, map_mul] at hp ⊢; rw [hp]; simp [chartSubring]
    · simp [chartSubring]
  exact congrArg (fun f => f H) this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem scaled_mem (s : Set Ω) {x : Ω} (hx : x ∈ Algebra.adjoin k s) :
    ∃ γ : k, γ ≠ 0 ∧ w (algebraMap k Ω γ) ≤ 1 ∧ algebraMap k Ω γ * x ∈ Algebra.adjoin (valuationRing k w) s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simp, by simpa using Algebra.subset_adjoin hx⟩
  | algebraMap c =>
    by_cases hc : w (algebraMap k Ω c) ≤ 1
    · refine ⟨1, one_ne_zero, by simp, ?_⟩
      rw [map_one, one_mul]
      exact Subalgebra.algebraMap_mem _ (⟨c, hc⟩ : valuationRing k w)
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      refine ⟨c⁻¹, inv_ne_zero hc0, ?_, ?_⟩
      · rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      · rw [← map_mul, inv_mul_cancel₀ hc0, map_one]; exact one_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a, ha0, ha1, hax⟩ := hx
    obtain ⟨b, hb0, hb1, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha0 hb0, by rw [map_mul, map_mul]; exact mul_le_one' ha1 hb1, ?_⟩
    have e : algebraMap k Ω (a * b) * (x + y) = algebraMap k Ω b * (algebraMap k Ω a * x) +
        algebraMap k Ω a * (algebraMap k Ω b * y) := by rw [map_mul]; ring
    rw [e]
    refine add_mem (mul_mem ?_ hax) (mul_mem ?_ hby)
    · exact Subalgebra.algebraMap_mem _ (⟨b, hb1⟩ : valuationRing k w)
    · exact Subalgebra.algebraMap_mem _ (⟨a, ha1⟩ : valuationRing k w)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha0, ha1, hax⟩ := hx
    obtain ⟨b, hb0, hb1, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha0 hb0, by rw [map_mul, map_mul]; exact mul_le_one' ha1 hb1, ?_⟩
    have e : algebraMap k Ω (a * b) * (x * y) = (algebraMap k Ω a * x) * (algebraMap k Ω b * y) := by
      rw [map_mul]; ring
    rw [e]; exact mul_mem hax hby

theorem scaled_polynomial_eq (s : Set Ω) (f : Polynomial Ω) (hf : ∀ n, f.coeff n ∈ Algebra.adjoin k s) :
    ∃ γ : k, γ ≠ 0 ∧ ∀ n, algebraMap k Ω γ * f.coeff n ∈ Algebra.adjoin (valuationRing k w) s := by
  classical
  have key : ∀ t : Finset ℕ, ∃ γ : k, γ ≠ 0 ∧ w (algebraMap k Ω γ) ≤ 1 ∧
      ∀ n ∈ t, algebraMap k Ω γ * f.coeff n ∈ Algebra.adjoin (valuationRing k w) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
    | insert n t _ ih =>
      obtain ⟨a, ha0, ha1, hat⟩ := ih
      obtain ⟨b, hb0, hb1, hbn⟩ := scaled_mem (w := w) s (hf n)
      refine ⟨a * b, mul_ne_zero ha0 hb0, by rw [map_mul, map_mul]; exact mul_le_one' ha1 hb1, ?_⟩
      intro m hm
      rcases Finset.mem_insert.1 hm with rfl | hm
      · rw [map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ (⟨a, ha1⟩ : valuationRing k w)) hbn
      · rw [map_mul, mul_comm (algebraMap k Ω a), mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ (⟨b, hb1⟩ : valuationRing k w)) (hat m hm)
  obtain ⟨γ, hγ0, -, hγ⟩ := key f.support
  refine ⟨γ, hγ0, fun n => ?_⟩
  by_cases hn : n ∈ f.support
  · exact hγ n hn
  · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]; exact zero_mem _

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
