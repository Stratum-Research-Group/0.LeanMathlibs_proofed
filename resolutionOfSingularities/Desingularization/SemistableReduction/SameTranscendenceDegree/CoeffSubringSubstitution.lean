import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangeAndTaylorPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {ι : Type}

noncomputable def substRingHom (φ : ι → MvPolynomial (Fin 2) Ω) : (MvPolynomial ι k)[X] →+* MvPolynomial (Fin 2) Ω :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k Ω)) φ) (MvPolynomial.X 1)

theorem eval_eval₂Hom_eq_aeval_eval (φ : ι → MvPolynomial (Fin 2) Ω) (y : Fin 2 → Ω) (c : MvPolynomial ι k) :
    MvPolynomial.eval y (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k Ω)) φ c) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval y (φ j)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]

theorem eval_substRingHom (φ : ι → MvPolynomial (Fin 2) Ω) (y : Fin 2 → Ω) (H : (MvPolynomial ι k)[X]) :
    MvPolynomial.eval y (substRingHom φ H) = (specializeCoeffs H (fun j => MvPolynomial.eval y (φ j))).eval (y 1) := by
  simp only [specializeCoeffs, Polynomial.eval_map, substRingHom, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  congr 1
  exact RingHom.ext fun c => eval_eval₂Hom_eq_aeval_eval φ y c

end

section
variable {Ω : Type u} [Field Ω]

noncomputable def coeffSubring (A : Subring Ω) : Subring (MvPolynomial (Fin 2) Ω) := (MvPolynomial.map A.subtype).range

theorem coeff_mem_of_mem_coeffSubring {A : Subring Ω} {F : MvPolynomial (Fin 2) Ω} (hF : F ∈ coeffSubring A) (d) : F.coeff d ∈ A := by
  obtain ⟨G, rfl⟩ := hF
  rw [MvPolynomial.coeff_map]; exact (G.coeff d).2

theorem C_mem_coeffSubring {A : Subring Ω} {a : Ω} (ha : a ∈ A) : MvPolynomial.C a ∈ coeffSubring A :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by simp⟩

theorem X_mem_coeffSubring (A : Subring Ω) (n : Fin 2) : MvPolynomial.X n ∈ coeffSubring A :=
  ⟨MvPolynomial.X n, by simp⟩

theorem pderiv_mem_coeffSubring {A : Subring Ω} {F : MvPolynomial (Fin 2) Ω} (hF : F ∈ coeffSubring A) (j : Fin 2) :
    MvPolynomial.pderiv j F ∈ coeffSubring A := by
  obtain ⟨G, rfl⟩ := hF
  exact ⟨MvPolynomial.pderiv j G, by simp [MvPolynomial.pderiv_map]⟩

theorem aeval_mem_coeffSubring {A : Subring Ω} {g : Fin 2 → MvPolynomial (Fin 2) Ω} (hg : ∀ m, g m ∈ coeffSubring A)
    {F : MvPolynomial (Fin 2) Ω} (hF : F ∈ coeffSubring A) : MvPolynomial.aeval g F ∈ coeffSubring A := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.aeval_C] using C_mem_coeffSubring a.2
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p n hp => simpa using mul_mem hp (hg n)

theorem pderiv_aeval_eq_sum (g : Fin 2 → MvPolynomial (Fin 2) Ω) (F : MvPolynomial (Fin 2) Ω) (j : Fin 2) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g F) =
      ∑ m, MvPolynomial.aeval g (MvPolynomial.pderiv m F) * MvPolynomial.pderiv j (g m) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp, MvPolynomial.pderiv_X,
      Fin.sum_univ_two]
    fin_cases n <;> simp <;> ring

variable (w : Valuation Ω ℝ≥0)

theorem valuation_eval_le_one {F : MvPolynomial (Fin 2) Ω} (hF : F ∈ coeffSubring w.integer) {y : Fin 2 → Ω}
    (hy : ∀ j, w (y j) ≤ 1) : w (MvPolynomial.eval y F) ≤ 1 := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C, Subring.coe_subtype]; exact a.2
  | add p q hp hq => simpa using (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp => simpa using mul_le_one' hp (hy n)

theorem valuation_eval_sub_eval_lt {F : MvPolynomial (Fin 2) Ω} (hF : F ∈ coeffSubring w.integer) {y y' : Fin 2 → Ω}
    (hy : ∀ j, w (y j) ≤ 1) (hy' : ∀ j, w (y' j) ≤ 1) {r : ℝ≥0} (hr : ∀ j, w (y j - y' j) < r) :
    w (MvPolynomial.eval y F - MvPolynomial.eval y' F) < r := by
  have r0 : 0 < r := lt_of_le_of_lt zero_le (hr 0)
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simpa using r0
  | add p q hp hq =>
    simp only [map_add]
    rw [add_sub_add_comm]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hp hq)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    have e : MvPolynomial.eval y (MvPolynomial.map w.integer.subtype p) * y n -
        MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p) * y' n =
        (MvPolynomial.eval y (MvPolynomial.map w.integer.subtype p) -
          MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p)) * y n +
        MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p) * (y n - y' n) := by ring
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hy n)) hp
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_eval_le_one w ⟨p, rfl⟩ hy')) (hr n)

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {ι : Type}

theorem substRingHom_X (φ : ι → MvPolynomial (Fin 2) Ω) : substRingHom (k := k) φ Polynomial.X = MvPolynomial.X 1 := by
  simp [substRingHom]

theorem substRingHom_C_X (φ : ι → MvPolynomial (Fin 2) Ω) (j : ι) :
    substRingHom (k := k) φ (Polynomial.C (MvPolynomial.X j)) = φ j := by
  simp [substRingHom]

theorem substRingHom_C_C (φ : ι → MvPolynomial (Fin 2) Ω) (a : k) :
    substRingHom φ (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C (algebraMap k Ω a) := by
  simp [substRingHom]

theorem substRingHom_mem_coeffSubring {A : Subring Ω} (hk : ∀ a : k, algebraMap k Ω a ∈ A) {φ : ι → MvPolynomial (Fin 2) Ω}
    (hφ : ∀ j, φ j ∈ coeffSubring A) (H : (MvPolynomial ι k)[X]) : substRingHom φ H ∈ coeffSubring A := by
  have hC : ∀ c : MvPolynomial ι k, substRingHom φ (Polynomial.C c) ∈ coeffSubring A := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => rw [substRingHom_C_C]; exact C_mem_coeffSubring (hk a)
    | add p q hp hq => rw [Polynomial.C_add, map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [Polynomial.C_mul, map_mul, substRingHom_C_X]; exact mul_mem hp (hφ j)
  induction H using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow, substRingHom_X]; exact mul_mem (hC c) (pow_mem (X_mem_coeffSubring A 1) _)

theorem eval_pderiv_one_substRingHom {φ : ι → MvPolynomial (Fin 2) Ω} (hφ : ∀ j, MvPolynomial.pderiv 1 (φ j) = 0)
    (y : Fin 2 → Ω) (H : (MvPolynomial ι k)[X]) :
    MvPolynomial.eval y (MvPolynomial.pderiv 1 (substRingHom φ H)) =
      (derivative (specializeCoeffs H (fun j => MvPolynomial.eval y (φ j)))).eval (y 1) := by
  have hC : ∀ c : MvPolynomial ι k, MvPolynomial.pderiv 1 (substRingHom φ (Polynomial.C c)) = 0 := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => rw [substRingHom_C_C, MvPolynomial.pderiv_C]
    | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp => rw [Polynomial.C_mul, map_mul, substRingHom_C_X, Derivation.leibniz, hp, hφ]; simp
  induction H using Polynomial.induction_on with
  | C c => simp only [hC c, specializeCoeffs, Polynomial.map_C, derivative_C, eval_zero, map_zero]
  | add p q hp hq => simp only [map_add, specializeCoeffs, Polynomial.map_add, derivative_add, eval_add] at *; rw [hp, hq]
  | monomial n c ih =>
    have e : (Polynomial.C c * Polynomial.X ^ (n + 1) : (MvPolynomial ι k)[X]) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [e, map_mul, substRingHom_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_X]
    simp only [specializeCoeffs, Polynomial.map_mul, Polynomial.map_X, derivative_mul, derivative_X, eval_add, eval_mul,
      eval_X, eval_one, map_add, map_mul, MvPolynomial.eval_X, Pi.single_eq_same, map_one] at *
    rw [ih, eval_substRingHom]
    simp [specializeCoeffs, substRingHom_X]; ring

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {ι : Type} {l : IntermediateField k Ω}

noncomputable def evalInField (sl : ι → l) (θl : l) : (MvPolynomial ι k)[X] →+* l :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap k l) sl) θl

theorem coe_evalInField (sl : ι → l) (θl : l) (H : (MvPolynomial ι k)[X]) :
    ((evalInField sl θl H : l) : Ω) = (specializeCoeffs H (fun j => (sl j : Ω))).eval (θl : Ω) := by
  have h1 : (algebraMap l Ω).comp (MvPolynomial.eval₂Hom (algebraMap k l) sl) =
      (MvPolynomial.aeval (fun j => (sl j : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [MvPolynomial.aeval_C]
    · intro j; simp
  change algebraMap l Ω (evalInField sl θl H) = _
  simp only [evalInField, Polynomial.coe_eval₂RingHom, specializeCoeffs, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂, h1]; rfl

theorem derivation_evalInField_eq_pderiv (D : Derivation k l Ω) (sl : ι → l) (θl : l) (φ : ι → MvPolynomial (Fin 2) Ω)
    (y : Fin 2 → Ω) (c0 : Ω) (hy : ∀ j, MvPolynomial.eval y (φ j) = sl j) (hy1 : y 1 = θl)
    (hD : ∀ j, D (sl j) = MvPolynomial.eval y (MvPolynomial.pderiv 0 (φ j)) * c0 +
      MvPolynomial.eval y (MvPolynomial.pderiv 1 (φ j)) * D θl) (H : (MvPolynomial ι k)[X]) :
    D (evalInField sl θl H) = MvPolynomial.eval y (MvPolynomial.pderiv 0 (substRingHom φ H)) * c0 +
      MvPolynomial.eval y (MvPolynomial.pderiv 1 (substRingHom φ H)) * D θl := by
  have hE : ∀ H, MvPolynomial.eval y (substRingHom φ H) = (evalInField sl θl H : Ω) := by
    intro H
    rw [eval_substRingHom, coe_evalInField, hy1]
    congr 2; funext j; exact hy j
  let Pr : (MvPolynomial ι k)[X] → Prop := fun H => D (evalInField sl θl H) =
    MvPolynomial.eval y (MvPolynomial.pderiv 0 (substRingHom φ H)) * c0 +
      MvPolynomial.eval y (MvPolynomial.pderiv 1 (substRingHom φ H)) * D θl
  have hmul : ∀ A B, Pr A → Pr B → Pr (A * B) := by
    intro A B hA hB
    simp only [Pr, map_mul, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
      IntermediateField.algebraMap_apply, MvPolynomial.eval_mul, map_add] at *
    rw [hA, hB, ← hE A, ← hE B]; ring
  have hadd : ∀ A B, Pr A → Pr B → Pr (A + B) := by
    intro A B hA hB
    simp only [Pr, map_add, MvPolynomial.eval_add] at *
    rw [hA, hB]; ring
  have hC : ∀ c : MvPolynomial ι k, Pr (Polynomial.C c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
      simp only [Pr, substRingHom_C_C, MvPolynomial.pderiv_C, map_zero, zero_mul, add_zero]
      have : evalInField sl θl (Polynomial.C (MvPolynomial.C a)) = algebraMap k l a := by simp [evalInField]
      rw [this, Derivation.map_algebraMap]
    | add p q hp hq => rw [Polynomial.C_add]; exact hadd _ _ hp hq
    | mul_X p j hp =>
      rw [Polynomial.C_mul]
      refine hmul _ _ hp ?_
      simp only [Pr, substRingHom_C_X]
      have : evalInField sl θl (Polynomial.C (MvPolynomial.X j)) = sl j := by simp [evalInField]
      rw [this, hD j]
  have hX : Pr Polynomial.X := by
    simp only [Pr, substRingHom_X, MvPolynomial.pderiv_X]
    have : evalInField sl θl Polynomial.X = θl := by simp [evalInField]
    rw [this]; simp
  induction H using Polynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => exact hadd _ _ hp hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]; exact hmul _ _ ih hX

end
end Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
