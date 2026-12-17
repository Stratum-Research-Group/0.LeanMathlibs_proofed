import Desingularization.SemistableReduction.SameTranscendenceDegree.EvalInSubalgebra
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem mem_henselization_top (x : Ω) : x ∈ Desingularization.henselization w (⊤ : IntermediateField k Ω) := by
  refine ⟨?_, fun ε hε => ⟨x, IntermediateField.mem_top, by simpa using hε⟩⟩
  have := isSeparable_algebraMap (K := Ω) (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k Ω))
  simpa using this

theorem eval_aeval (g : Fin 2 → MvPolynomial (Fin 2) Ω) (y : Fin 2 → Ω) (F : MvPolynomial (Fin 2) Ω) :
    MvPolynomial.eval y (MvPolynomial.aeval g F) = MvPolynomial.eval (fun n => MvPolynomial.eval y (g n)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

noncomputable def jacobianDet (U : Fin 2 → MvPolynomial (Fin 2) Ω) (y : Fin 2 → Ω) : Ω :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.eval y (MvPolynomial.pderiv j (U i)))

theorem jacobianDet_eq (U : Fin 2 → MvPolynomial (Fin 2) Ω) (y : Fin 2 → Ω) :
    jacobianDet U y = MvPolynomial.eval y (MvPolynomial.pderiv 0 (U 0)) * MvPolynomial.eval y (MvPolynomial.pderiv 1 (U 1)) -
      MvPolynomial.eval y (MvPolynomial.pderiv 1 (U 0)) * MvPolynomial.eval y (MvPolynomial.pderiv 0 (U 1)) := by
  simp [jacobianDet, Matrix.det_fin_two]

theorem valuation_det_sub_det_lt {a b c d a' b' c' d' : Ω} {r : ℝ≥0} (ha : w a ≤ 1) (hd : w d ≤ 1) (hb' : w b' ≤ 1)
    (hc : w c ≤ 1) (ha' : w a' ≤ 1) (hc' : w c' ≤ 1) (h1 : w (a - a') < r) (h2 : w (d - d') < r)
    (h3 : w (b - b') < r) (h4 : w (c - c') < r) : w ((a * d - b * c) - (a' * d' - b' * c')) < r := by
  have e : (a * d - b * c) - (a' * d' - b' * c') =
      ((a - a') * d + a' * (d - d')) - ((b - b') * c + b' * (c - c')) := by ring
  rw [e]
  have m1 : ∀ x y : Ω, w x < r → w y ≤ 1 → w (x * y) < r := fun x y hx hy => by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx
  have m2 : ∀ x y : Ω, w x ≤ 1 → w y < r → w (x * y) < r := fun x y hx hy => by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (m1 _ _ h1 hd) (m2 _ _ ha' h2)))
      (lt_of_le_of_lt (w.map_add _ _) (max_lt (m1 _ _ h3 hc) (m2 _ _ hb' h4))))

theorem exists_unique_zero_of_newtonHenselSquareSystem (hH : ImmediateExtensions.NewtonHenselSquareSystem k Ω w) (U : Fin 2 → MvPolynomial (Fin 2) Ω)
    (hU : ∀ m, U m ∈ coeffSubring w.integer) (b : Fin 2 → Ω) (hb : ∀ j, w (b j) ≤ 1) (ν : Ω) (hν0 : ν ≠ 0)
    (hν1 : w ν ≤ 1) (δ : ℝ≥0) (hδ : ∀ m, w (MvPolynomial.eval b (U m)) ≤ δ)
    (hδJ : δ < w (ν * jacobianDet U b) ^ 2) :
    ∃ u : Fin 2 → Ω, (∀ m, MvPolynomial.eval u (U m) = 0) ∧
      w (u 0 - b 0) < w ν * w (ν * jacobianDet U b) ∧ w (u 1 - b 1) < w (ν * jacobianDet U b) ∧
      w (u 0 - b 0) * w (ν * jacobianDet U b) ≤ w ν * δ ∧ jacobianDet U u ≠ 0 ∧
      ∀ u' : Fin 2 → Ω, (∀ m, MvPolynomial.eval u' (U m) = 0) → w (u' 0 - b 0) < w ν * w (ν * jacobianDet U b) →
        w (u' 1 - b 1) < w (ν * jacobianDet U b) → u' = u := by
  let g : Fin 2 → MvPolynomial (Fin 2) Ω :=
    ![MvPolynomial.C (b 0) + MvPolynomial.C ν * MvPolynomial.X 0, MvPolynomial.X 1]
  let N : Fin 2 → MvPolynomial (Fin 2) Ω := fun m => MvPolynomial.aeval g (U m)
  have hgm : ∀ n, g n ∈ coeffSubring w.integer := by
    intro n; fin_cases n
    · exact add_mem (C_mem_coeffSubring (hb 0)) (mul_mem (C_mem_coeffSubring hν1) (X_mem_coeffSubring _ 0))
    · exact X_mem_coeffSubring _ 1
  have hNm : ∀ m, N m ∈ coeffSubring w.integer := fun m => aeval_mem_coeffSubring hgm (hU m)
  let gy : (Fin 2 → Ω) → Fin 2 → Ω := fun y => ![b 0 + ν * y 0, y 1]
  have hgy : ∀ y, (fun n => MvPolynomial.eval y (g n)) = gy y := by
    intro y; funext n; fin_cases n <;> simp [g, gy]
  have hevN : ∀ y m, MvPolynomial.eval y (N m) = MvPolynomial.eval (gy y) (U m) := by
    intro y m; simp only [N]; rw [eval_aeval, hgy]
  have hd0 : ∀ y m, MvPolynomial.eval y (MvPolynomial.pderiv 0 (N m)) =
      MvPolynomial.eval (gy y) (MvPolynomial.pderiv 0 (U m)) * ν := by
    intro y m
    simp only [N]
    rw [pderiv_aeval_eq_sum, Fin.sum_univ_two, map_add, map_mul, map_mul, eval_aeval, eval_aeval, hgy]
    simp [g, MvPolynomial.pderiv_X]
  have hd1 : ∀ y m, MvPolynomial.eval y (MvPolynomial.pderiv 1 (N m)) =
      MvPolynomial.eval (gy y) (MvPolynomial.pderiv 1 (U m)) := by
    intro y m
    simp only [N]
    rw [pderiv_aeval_eq_sum, Fin.sum_univ_two, map_add, map_mul, map_mul, eval_aeval, eval_aeval, hgy]
    simp [g, MvPolynomial.pderiv_X]
  have hJN : ∀ y, jacobianDet N y = ν * jacobianDet U (gy y) := by
    intro y; rw [jacobianDet_eq, jacobianDet_eq, hd0, hd0, hd1, hd1]; ring
  let X₀ : Fin 2 → Ω := ![0, b 1]
  have hX₀ : gy X₀ = b := by funext n; fin_cases n <;> simp [gy, X₀]
  have hJ0 : jacobianDet N X₀ = ν * jacobianDet U b := by rw [hJN, hX₀]
  set J := ν * jacobianDet U b with hJdef
  have hwν : 0 < w ν := (Valuation.pos_iff w).2 hν0
  have hle : ∀ y, (∀ j, w (y j) ≤ 1) → ∀ m j,
      w (MvPolynomial.eval y (MvPolynomial.pderiv j (N m))) ≤ 1 :=
    fun y hy m j => valuation_eval_le_one w (pderiv_mem_coeffSubring (hNm m) j) hy
  have hX₀1 : ∀ j, w (X₀ j) ≤ 1 := by intro j; fin_cases j <;> simp [X₀, hb 1]
  have hJ1 : w J ≤ 1 := by
    rw [← hJ0, jacobianDet_eq]
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;>
      exact mul_le_one' (hle _ hX₀1 _ _) (hle _ hX₀1 _ _)
  have hJpos : 0 < w J := by
    have : 0 < w J ^ 2 := lt_of_le_of_lt zero_le hδJ
    exact pos_of_ne_zero (fun h => by rw [h] at this; simp at this)
  obtain ⟨X, -, hXz, hXJ, hXδ, huniq⟩ := hH ⊤ 2 N X₀ (jacobianDet N X₀)
    (fun i d => ⟨mem_henselization_top _, coeff_mem_of_mem_coeffSubring (hNm i) d⟩)
    (fun j => ⟨mem_henselization_top _, hX₀1 j⟩) rfl
    (fun i => by rw [hevN, hX₀, hJ0]; exact lt_of_le_of_lt (hδ i) hδJ)
  rw [hJ0] at hXJ hXδ huniq
  have hX1 : ∀ j, w (X j) ≤ 1 := by
    intro j
    have e : X j = (X j - X₀ j) + X₀ j := by ring
    rw [e]; exact (w.map_add _ _).trans (max_le ((hXJ j).le.trans hJ1) (hX₀1 j))
  have hu0 : gy X 0 - b 0 = ν * X 0 := by simp [gy]
  have hX00 : X 0 - X₀ 0 = X 0 := by simp [X₀]
  refine ⟨gy X, fun m => by rw [← hevN]; exact hXz m, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu0, map_mul]
    have := hXJ 0; rw [hX00] at this
    exact mul_lt_mul_of_pos_left this hwν
  · simpa [gy, X₀] using hXJ 1
  · rw [hu0, map_mul, mul_assoc]
    have := hXδ δ (fun i => by rw [hevN, hX₀]; exact hδ i) 0
    rw [hX00] at this
    exact mul_le_mul_of_nonneg_left this zero_le
  · intro h0
    have hJX : jacobianDet N X = 0 := by rw [hJN, h0, mul_zero]
    have hclose : w (jacobianDet N X - jacobianDet N X₀) < w J := by
      rw [jacobianDet_eq, jacobianDet_eq]
      refine valuation_det_sub_det_lt (hle _ hX1 _ _) (hle _ hX1 _ _) (hle _ hX₀1 _ _) (hle _ hX1 _ _) (hle _ hX₀1 _ _)
        (hle _ hX₀1 _ _) ?_ ?_ ?_ ?_ <;>
        exact valuation_eval_sub_eval_lt w (pderiv_mem_coeffSubring (hNm _) _) hX1 hX₀1 hXJ
    rw [hJX, zero_sub, Valuation.map_neg, hJ0] at hclose
    exact lt_irrefl _ hclose
  · intro u' hu' h0 h1
    let X' : Fin 2 → Ω := ![(u' 0 - b 0) / ν, u' 1]
    have hgX' : gy X' = u' := by
      funext n; fin_cases n
      · simp [gy, X']; field_simp; ring
      · simp [gy, X']
    have := huniq X' (fun i => by rw [hevN, hgX']; exact hu' i) (fun j => by
      fin_cases j
      · simp only [X', X₀]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_zero, map_div₀]
        rw [div_lt_iff₀ hwν, mul_comm]; exact h0
      · simpa [X', X₀] using h1)
    rw [← hgX', this]

end Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
