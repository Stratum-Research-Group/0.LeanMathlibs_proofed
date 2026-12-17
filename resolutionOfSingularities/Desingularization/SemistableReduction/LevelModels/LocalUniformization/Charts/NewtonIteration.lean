import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonPolynomialEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def newtonIterate (G : Polynomial Ω) (θ₀ : Ω) : ℕ → Ω
  | 0 => θ₀
  | j + 1 => newtonIterate G θ₀ j - G.eval (newtonIterate G θ₀ j) / (derivative G).eval (newtonIterate G θ₀ j)

theorem exists_eval_sub_eq_mul {R : Subalgebra (groundValuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {a b : Ω}
    (ha : a ∈ R) (hb : b ∈ R) : ∃ q ∈ R, P.eval a - P.eval b = (a - b) * q :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_sub_eq_mul (S := R.toSubring) hP ha hb

theorem exists_eval_eq_add_derivative_add_sq_mul {R : Subalgebra (groundValuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {a b : Ω}
    (ha : a ∈ R) (hb : b ∈ R) :
    ∃ q ∈ R, P.eval a = P.eval b + (a - b) * (derivative P).eval b + (a - b) ^ 2 * q :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_eq_add_derivative_add_sq_mul (S := R.toSubring) hP ha hb

theorem eval_mem_of_coeff_mem {R : Subalgebra (groundValuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {a : Ω}
    (ha : a ∈ R) : P.eval a ∈ R :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.eval_mem_of_coeff_mem (S := R.toSubring) hP ha

theorem valuation_eval_le_one {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {a : Ω} (ha : w a ≤ 1) :
    w (P.eval a) ≤ 1 :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.eval_mem_of_coeff_mem (S := w.integer) hP ha

theorem valuation_eval_sub_le {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) {a b : Ω} (ha : w a ≤ 1)
    (hb : w b ≤ 1) : w (P.eval a - P.eval b) ≤ w (a - b) := by
  obtain ⟨q, hq, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_sub_eq_mul (S := w.integer) hP ha hb
  rw [e, map_mul]
  exact mul_le_of_le_one_right' hq

theorem valuation_le_one_of_monic_of_eval_eq_zero {P : Polynomial Ω} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {a : Ω}
    (ha : P.eval a = 0) : w a ≤ 1 := by
  have hl : P ∈ Polynomial.lifts w.integer.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hi : IsIntegral w.integer a := ⟨Q, hQm, by rw [← ha, ← hQ, eval_map]; rfl⟩
  exact (Valuation.integer.integers w).mem_of_integral hi

theorem valuation_le_one_of_isIntegral {A : Subalgebra (groundValuationRing k w) Ω} (hA : ∀ f ∈ A, w f ≤ 1) {a : Ω}
    (ha : IsIntegral A a) : w a ≤ 1 := by
  obtain ⟨p, hpm, hp⟩ := ha
  refine valuation_le_one_of_monic_of_eval_eq_zero (P := p.map (algebraMap A Ω)) (hpm.map _) (fun i => ?_) ?_
  · rw [coeff_map]
    exact hA _ (p.coeff i).2
  · rw [eval_map]
    exact hp

theorem newton_sub_root_eq_sq_mul_div {G : Polynomial Ω} {x θ q : Ω} (hu : (derivative G).eval x ≠ 0)
    (hT : G.eval θ = G.eval x + (θ - x) * (derivative G).eval x + (θ - x) ^ 2 * q) (h0 : G.eval θ = 0) :
    x - G.eval x / (derivative G).eval x - θ = (x - θ) ^ 2 * q / (derivative G).eval x := by
  have : G.eval x = (x - θ) * (derivative G).eval x - (x - θ) ^ 2 * q := by
    linear_combination (-1 : Ω) * hT + h0
  rw [this]
  field_simp
  ring

namespace IsHenselRoot
variable {A A' R : Subalgebra (groundValuationRing k w) Ω} {G : Polynomial Ω} {θ₀ θ : Ω} (h : IsHenselRoot w A G θ₀ θ)
include h

theorem mono (hA : A ≤ A') : IsHenselRoot w A' G θ₀ θ :=
  ⟨h.1, fun i => hA (h.2.1 i), hA h.2.2.1, h.2.2.2⟩

theorem isIntegral : IsIntegral A θ := by
  have hl : G ∈ Polynomial.lifts (algebraMap A Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, h.2.1 n⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.1
  exact ⟨Q, hQm, by rw [← eval_map, hQ]; exact h.2.2.2.1⟩

theorem valuation_le_one (hA : ∀ f ∈ A, w f ≤ 1) : w θ ≤ 1 := valuation_le_one_of_isIntegral hA h.isIntegral

theorem exists_eval_eq_sub_mul_unit (hA : A ≤ R) (hR : ∀ f ∈ R, w f ≤ 1) (hθ : θ ∈ R) {a : Ω} (ha : a ∈ R) (h1 : w (a - θ) < 1) :
    ∃ e ∈ R, w e = 1 ∧ G.eval a = (a - θ) * e := by
  have hG : ∀ i, G.coeff i ∈ R := fun i => hA (h.2.1 i)
  obtain ⟨q, hq, e⟩ := exists_eval_eq_add_derivative_add_sq_mul hG ha hθ
  refine ⟨(derivative G).eval θ + (a - θ) * q,
    add_mem (eval_mem_of_coeff_mem (fun i => coeff_derivative_mem (S := R.toSubring) hG i) hθ) (mul_mem (sub_mem ha hθ) hq), ?_, ?_⟩
  · have : w ((a - θ) * q) < w ((derivative G).eval θ) := by
      rw [map_mul, h.2.2.2.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR _ hq)) h1
    rw [Valuation.map_add_eq_of_lt_left _ this, h.2.2.2.2.1]
  · rw [e, h.2.2.2.1]
    ring

theorem valuation_derivative_eval_eq_one (hA : ∀ f ∈ A, w f ≤ 1) {x : Ω} (hx : w (x - θ) < 1) :
    w x ≤ 1 ∧ w ((derivative G).eval x) = 1 := by
  have hθ1 := h.valuation_le_one hA
  have hx1 : w x ≤ 1 := by
    have : x = (x - θ) + θ := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hx.le hθ1)
  refine ⟨hx1, ?_⟩
  have hG : ∀ i, w ((derivative G).coeff i) ≤ 1 :=
    coeff_derivative_mem (S := w.integer) (fun i => hA _ (h.2.1 i))
  have h2 := valuation_eval_sub_le hG hx1 hθ1
  rw [← h.2.2.2.2.1]
  exact Valuation.map_eq_of_sub_lt _ (by rw [h.2.2.2.2.1]; exact lt_of_le_of_lt h2 hx)

theorem valuation_newtonIterate_sub_le (hA : ∀ f ∈ A, w f ≤ 1) (j : ℕ) :
    w (newtonIterate G θ₀ j - θ) ≤ w (θ₀ - θ) ^ 2 ^ j ∧ w ((derivative G).eval (newtonIterate G θ₀ j)) = 1 := by
  have hr : w (θ₀ - θ) < 1 := by
    rw [Valuation.map_sub_swap]
    exact h.2.2.2.2.2
  have hθ1 := h.valuation_le_one hA
  have hbd : ∀ j, w (newtonIterate G θ₀ j - θ) ≤ w (θ₀ - θ) ^ 2 ^ j := by
    intro j
    induction j with
    | zero => simp [newtonIterate]
    | succ j ih =>
      have hlt : w (newtonIterate G θ₀ j - θ) < 1 :=
        lt_of_le_of_lt (ih.trans (pow_le_pow_of_le_one zero_le hr.le (Nat.one_le_two_pow))) (by simpa using hr)
      obtain ⟨hx1, hu⟩ := h.valuation_derivative_eval_eq_one hA hlt
      obtain ⟨q, hq, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.exists_eval_eq_add_derivative_add_sq_mul (S := w.integer) (fun i => hA _ (h.2.1 i)) hθ1 hx1
      have hu0 : (derivative G).eval (newtonIterate G θ₀ j) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hu
        exact zero_ne_one hu
      rw [newtonIterate, newton_sub_root_eq_sq_mul_div hu0 e h.2.2.2.1, map_div₀, map_mul, hu, div_one, map_pow, pow_succ 2 j, pow_mul]
      exact mul_le_of_le_of_le_one (pow_le_pow_left₀ zero_le ih 2) hq
  refine ⟨hbd j, (h.valuation_derivative_eval_eq_one hA (lt_of_le_of_lt ((hbd j).trans
    (pow_le_pow_of_le_one zero_le hr.le Nat.one_le_two_pow)) (by simpa using hr))).2⟩

theorem newtonIterate_mem (hA : A ≤ R) (hR : ∀ f ∈ R, w f ≤ 1) (hc : localizationAtCenterSubalgebra w R = R) (j : ℕ) : newtonIterate G θ₀ j ∈ R := by
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR f (hA hf)
  have hG : ∀ i, G.coeff i ∈ R := fun i => hA (h.2.1 i)
  induction j with
  | zero => exact hA h.2.2.1
  | succ j ih =>
    rw [newtonIterate]
    refine sub_mem ih ?_
    have hu : ((derivative G).eval (newtonIterate G θ₀ j))⁻¹ ∈ R := by
      rw [← hc]
      exact ⟨1, one_mem _, _, eval_mem_of_coeff_mem (fun i => coeff_derivative_mem (S := R.toSubring) hG i) ih,
        (h.valuation_newtonIterate_sub_le hA1 j).2, by rw [one_div]⟩
    rw [div_eq_mul_inv]
    exact mul_mem (eval_mem_of_coeff_mem hG ih) hu

theorem newtonIterate_mem_intermediateField {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) (j : ℕ) :
    newtonIterate G θ₀ j ∈ F := by
  have hG : ∀ i, G.coeff i ∈ F.toSubalgebra.toSubring := fun i => hF _ (h.2.1 i)
  induction j with
  | zero => exact hF _ h.2.2.1
  | succ j ih =>
    rw [newtonIterate]
    exact F.sub_mem ih (F.div_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.eval_mem_of_coeff_mem (S := F.toSubalgebra.toSubring) hG ih)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.eval_mem_of_coeff_mem (S := F.toSubalgebra.toSubring) (fun i => coeff_derivative_mem (S := F.toSubalgebra.toSubring) hG i) ih))

theorem exists_newtonIterate_sub_eq_pow_mul (hA : A ≤ R) (hR : ∀ f ∈ R, w f ≤ 1) (hc : localizationAtCenterSubalgebra w R = R) (hθ : θ ∈ R) (j : ℕ) :
    ∃ q ∈ R, newtonIterate G θ₀ j - θ = (θ₀ - θ) ^ 2 ^ j * q := by
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR f (hA hf)
  have hG : ∀ i, G.coeff i ∈ R := fun i => hA (h.2.1 i)
  induction j with
  | zero => exact ⟨1, one_mem _, by simp [newtonIterate]⟩
  | succ j ih =>
    obtain ⟨q, hq, e⟩ := ih
    have hx := h.newtonIterate_mem hA hR hc j
    obtain ⟨q2, hq2, e2⟩ := exists_eval_eq_add_derivative_add_sq_mul hG hθ hx
    have hu := (h.valuation_newtonIterate_sub_le hA1 j).2
    have hu0 : (derivative G).eval (newtonIterate G θ₀ j) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu
      exact zero_ne_one hu
    have hui : ((derivative G).eval (newtonIterate G θ₀ j))⁻¹ ∈ R := by
      rw [← hc]
      exact ⟨1, one_mem _, _, eval_mem_of_coeff_mem (fun i => coeff_derivative_mem (S := R.toSubring) hG i) hx, hu, by rw [one_div]⟩
    refine ⟨q ^ 2 * q2 * ((derivative G).eval (newtonIterate G θ₀ j))⁻¹,
      mul_mem (mul_mem (pow_mem hq 2) hq2) hui, ?_⟩
    rw [newtonIterate, newton_sub_root_eq_sq_mul_div hu0 e2 h.2.2.2.1, e, pow_succ 2 j, pow_mul]
    field_simp

theorem eventually_valuation_newtonIterate_sub_lt (hA : ∀ f ∈ A, w f ≤ 1) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ j₀, ∀ j, j₀ ≤ j → w (newtonIterate G θ₀ j - θ) < ε := by
  have hr : w (θ₀ - θ) < 1 := by
    rw [Valuation.map_sub_swap]
    exact h.2.2.2.2.2
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hε hr
  refine ⟨n, fun j hj => lt_of_le_of_lt ((h.valuation_newtonIterate_sub_le hA j).1.trans ?_) hn⟩
  exact pow_le_pow_of_le_one zero_le hr.le (hj.trans (Nat.lt_two_pow_self).le)

theorem isSeparable {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) : IsSeparable F θ := by
  have hl : G ∈ Polynomial.lifts (algebraMap F Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hF _ (h.2.1 n)⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.1
  have hint : IsIntegral F θ := ⟨Q, hQm, by rw [← eval_map, hQ]; exact h.2.2.2.1⟩
  obtain ⟨H, hH⟩ := minpoly.dvd F θ (p := Q) (by rw [aeval_def, ← eval_map, hQ]; exact h.2.2.2.1)
  rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  have h1 : (derivative G).eval θ = aeval θ (derivative Q) := by
    rw [← hQ, derivative_map, eval_map, aeval_def]
  have h2 : aeval θ (derivative Q) = 0 := by
    rw [hH, derivative_mul, hd, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have := h.2.2.2.2.1
  rw [h1, h2, map_zero] at this
  exact zero_ne_one this

theorem mem_henselization {F : IntermediateField k Ω} (hA : ∀ f ∈ A, w f ≤ 1) (hF : ∀ f ∈ A, f ∈ F) :
    θ ∈ henselization w F := by
  refine ⟨h.isSeparable hF, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := h.eventually_valuation_newtonIterate_sub_lt hA ε hε
  exact ⟨newtonIterate G θ₀ j, h.newtonIterate_mem_intermediateField hF j, by rw [Valuation.map_sub_swap]; exact hj j le_rfl⟩

theorem adjoin_subset_henselization {F : IntermediateField k Ω} (hA : ∀ f ∈ A, w f ≤ 1) (hF : ∀ f ∈ A, f ∈ F) :
    ((F ⊔ k⟮θ⟯ : IntermediateField k Ω) : Set Ω) ⊆ henselization w F := by
  intro a ha
  have hle : F ⊔ k⟮θ⟯ ≤ Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.henselizationField w F :=
    sup_le (fun x hx => Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization w F hx)
      (by rw [adjoin_simple_le_iff]; exact h.mem_henselization hA hF)
  exact hle ha

theorem isImmediate_sup_adjoin {F : IntermediateField k Ω} (hA : ∀ f ∈ A, w f ≤ 1) (hF : ∀ f ∈ A, f ∈ F) :
    IsImmediate w F (F ⊔ k⟮θ⟯) := by
  intro a ha ha0
  have hpos : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  exact (h.adjoin_subset_henselization hA hF ha).2 (w a) hpos

theorem isIntegral_intermediateField {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) : IsIntegral F θ := by
  have hl : G ∈ Polynomial.lifts (algebraMap F Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hF _ (h.2.1 n)⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.1
  exact ⟨Q, hQm, by rw [← eval_map, hQ]; exact h.2.2.2.1⟩

theorem minpoly_map_dvd {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) :
    (_root_.minpoly F θ).map (algebraMap F Ω) ∣ G := by
  have hl : G ∈ Polynomial.lifts (algebraMap F Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hF _ (h.2.1 n)⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts G).1 hl
  rw [← hQ]
  exact Polynomial.map_dvd _ (minpoly.dvd F θ (by rw [aeval_def, ← eval_map, hQ]; exact h.2.2.2.1))

theorem trdeg_eq_trdeg_sup_adjoin {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) :
    Algebra.trdeg k F = Algebra.trdeg k (F ⊔ k⟮θ⟯ : IntermediateField k Ω) := by
  have hint := h.isIntegral_intermediateField hF
  have e : (F⟮θ⟯.restrictScalars k) = F ⊔ k⟮θ⟯ := restrictScalars_adjoin_eq_sup (K := F) (S := {θ})
  have := isAlgebraic_adjoin_simple hint
  have : FaithfulSMul F F⟮θ⟯ :=
    (faithfulSMul_iff_algebraMap_injective F F⟮θ⟯).mpr (algebraMap F F⟮θ⟯).injective
  have : FaithfulSMul k F := (faithfulSMul_iff_algebraMap_injective k F).mpr (algebraMap k F).injective
  have h1 := trdeg_add_eq (A := F⟮θ⟯) k F
  rw [trdeg_eq_zero (R := F) (A := F⟮θ⟯), add_zero] at h1
  rw [h1, ← e]
  rfl

theorem minpoly_coeff_isIntegral {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) (i : ℕ) :
    IsIntegral A ((_root_.minpoly F θ).coeff i : Ω) := by
  have hl : G ∈ Polynomial.lifts (algebraMap A Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, h.2.1 n⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.1
  have := Polynomial.isIntegral_coeff_of_dvd Q ((_root_.minpoly F θ).map (algebraMap F Ω)) hQm
    ((minpoly.monic (h.isIntegral_intermediateField hF)).map _) (by rw [hQ]; exact h.minpoly_map_dvd hF) i
  rwa [coeff_map] at this

theorem isHenselRoot_minpoly_and_exists_unit {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) (hA : A ≤ A')
    (hA' : ∀ f ∈ A', w f ≤ 1) (hc : ∀ i, ((_root_.minpoly F θ).coeff i : Ω) ∈ A') :
    IsHenselRoot w A' ((_root_.minpoly F θ).map (algebraMap F Ω)) θ₀ θ ∧
      ∃ e ∈ A', w e = 1 ∧ G.eval θ₀ = e * ((_root_.minpoly F θ).map (algebraMap F Ω)).eval θ₀ := by
  set g := (_root_.minpoly F θ).map (algebraMap F Ω) with hg
  have hint := h.isIntegral_intermediateField hF
  have gm : g.Monic := (minpoly.monic hint).map _
  have gc : ∀ i, g.coeff i ∈ A' := fun i => by rw [hg, coeff_map]; exact hc i
  have Gc : ∀ i, G.coeff i ∈ A' := fun i => hA (h.2.1 i)
  have gθ : g.eval θ = 0 := by rw [hg, eval_map, ← aeval_def, minpoly.aeval]
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hA' f (hA hf)
  have hθ1 := h.valuation_le_one hA1
  have hθ₀1 : w θ₀ ≤ 1 := hA1 _ h.2.2.1
  obtain ⟨-, hHc⟩ := coeff_modByMonic_mem_and_coeff_divByMonic_mem (S := A'.toSubring) Gc gc gm
  set H := G /ₘ g with hH
  have hGH : G = g * H := by
    have := modByMonic_add_div G g
    rw [(modByMonic_eq_zero_iff_dvd gm).2 (h.minpoly_map_dvd hF), zero_add] at this
    exact this.symm
  have hle : ∀ {P : Polynomial Ω}, (∀ i, P.coeff i ∈ A') → ∀ i, w (P.coeff i) ≤ 1 :=
    fun hP i => hA' _ (hP i)
  have hd : (derivative G).eval θ = (derivative g).eval θ * H.eval θ := by
    rw [hGH, derivative_mul, eval_add, eval_mul, eval_mul, gθ, zero_mul, add_zero]
  have h11 := h.2.2.2.2.1
  rw [hd, map_mul] at h11
  obtain ⟨hg1, hH1⟩ := eq_one_and_eq_one_of_mul_eq_one
    (valuation_eval_le_one (fun i => hA' _ (coeff_derivative_mem (S := A'.toSubring) gc i)) hθ1)
    (valuation_eval_le_one (hle hHc) hθ1) h11
  refine ⟨⟨gm, gc, hA h.2.2.1, gθ, hg1, h.2.2.2.2.2⟩, H.eval θ₀, eval_mem_of_coeff_mem hHc (hA h.2.2.1), ?_, ?_⟩
  · have h2 := valuation_eval_sub_le (hle hHc) hθ₀1 hθ1
    have hr : w (θ₀ - θ) < 1 := by
      rw [Valuation.map_sub_swap]
      exact h.2.2.2.2.2
    rw [← hH1]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hH1]; exact lt_of_le_of_lt h2 hr)
  · conv_lhs => rw [hGH]
    rw [eval_mul, mul_comm]

theorem memIdealSpan_of_memIdealSpan_adjoin {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) (hA : ∀ f ∈ A, w f ≤ 1)
    (hmin : G.natDegree ≤ (_root_.minpoly F θ).natDegree) {ι : Type} [Fintype ι] {z : ι → Ω}
    (hz : ∀ i, z i ∈ F) {f : Ω} (hf : f ∈ F)
    (H : MemIdealSpan (localizationAtCenterSubalgebra w (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})) z f) : MemIdealSpan (localizationAtCenterSubalgebra w A) z f := by
  classical
  set B := A ⊔ Algebra.adjoin (groundValuationRing k w) {θ} with hB
  obtain ⟨a, ha, hfa⟩ := H
  have ha' : ∀ i, ∃ g ∈ B, ∃ d ∈ B, w d = 1 ∧ a i = g / d := fun i => ha i
  choose gg hgg dd hdd hd1 hgd using ha'
  set D := ∏ i, dd i with hD
  have hDB : D ∈ B := prod_mem fun i _ => hdd i
  have hD1 : w D = 1 := by
    rw [hD, map_prod]
    exact Finset.prod_eq_one fun i _ => hd1 i
  have hd0 : ∀ i, dd i ≠ 0 := fun i h0 => by
    have := hd1 i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  set E := fun i => gg i * ∏ j ∈ Finset.univ.erase i, dd j with hE
  have hEB : ∀ i, E i ∈ B := fun i => mul_mem (hgg i) (prod_mem fun j _ => hdd j)
  have hfD : f * D = ∑ i, E i * z i := by
    rw [hfa, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgd i, hD, ← Finset.mul_prod_erase Finset.univ dd (Finset.mem_univ i)]
    simp only [hE]
    field_simp [hd0 i]
  have hpoly : ∀ x ∈ B, ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ A) ∧ x = P.eval θ :=
    fun x hx => mem_sup_adjoin_singleton_iff.1 hx
  choose PE hPE hPEe using fun i => hpoly _ (hEB i)
  obtain ⟨PD, hPD, hPDe⟩ := hpoly _ hDB
  have Gc : ∀ i, G.coeff i ∈ A := h.2.1
  have hRE : ∀ i l, (PE i %ₘ G).coeff l ∈ A := fun i => (coeff_modByMonic_mem_and_coeff_divByMonic_mem (S := A.toSubring) (hPE i) Gc h.1).1
  have hModByMonicCoeffMem : ∀ l, (PD %ₘ G).coeff l ∈ A := (coeff_modByMonic_mem_and_coeff_divByMonic_mem (S := A.toSubring) hPD Gc h.1).1
  have hev : ∀ P : Polynomial Ω, (P %ₘ G).eval θ = P.eval θ := fun P => by
    conv_rhs => rw [← modByMonic_add_div P G]
    rw [eval_add, eval_mul, h.2.2.2.1, zero_mul, add_zero]
  have hdeg : ∀ P : Polynomial Ω, ∀ l, G.natDegree ≤ l → (P %ₘ G).coeff l = 0 := fun P l hl =>
    coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt P h.1).trans_le
      (by rw [degree_eq_natDegree h.1.ne_zero]; exact_mod_cast hl))
  set T := C f * (PD %ₘ G) - ∑ i, C (z i) * (PE i %ₘ G) with hT
  have hTc : ∀ l, T.coeff l = f * (PD %ₘ G).coeff l - ∑ i, z i * (PE i %ₘ G).coeff l := by
    intro l
    rw [hT, coeff_sub, coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul]
  have hEv : ∀ i, (PE i %ₘ G).eval θ = E i := fun i => by rw [hev, ← hPEe i]
  have hDv : (PD %ₘ G).eval θ = D := by rw [hev, ← hPDe]
  have hTθ : T.eval θ = 0 := by
    rw [hT, eval_sub, eval_mul, eval_C, hDv, eval_finsetSum, hfD, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, hEv i, mul_comm]
  have hCoeffMem : ∀ l, T.coeff l ∈ F := fun l => by
    rw [hTc]
    exact F.sub_mem (F.mul_mem hf (hF _ (hModByMonicCoeffMem l))) (sum_mem fun i _ => F.mul_mem (hz i) (hF _ (hRE i l)))
  have hT0 : ∀ l, T.coeff l = 0 := by
    have hl : T ∈ Polynomial.lifts (algebraMap F Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, hCoeffMem n⟩, rfl⟩
    obtain ⟨TF, hTFe⟩ := (Polynomial.mem_lifts T).1 hl
    have hhigh : ∀ l, G.natDegree ≤ l → TF.coeff l = 0 := fun l hl => by
      apply (algebraMap F Ω).injective
      have h1 : (PD %ₘ G).coeff l = 0 := hdeg PD l hl
      have h2 : ∀ i, (PE i %ₘ G).coeff l = 0 := fun i => hdeg (PE i) l hl
      rw [map_zero, ← coeff_map, hTFe, hTc, h1]
      simp [h2]
    by_cases h0 : TF = 0
    · intro l
      rw [← hTFe, h0, Polynomial.map_zero, coeff_zero]
    · exfalso
      have h1 := minpoly.degree_le_of_ne_zero F θ h0 (by rw [aeval_def, ← eval_map, hTFe, hTθ])
      have h2 : TF.degree < G.natDegree := (degree_lt_iff_coeff_zero TF _).2 fun m hm => hhigh m hm
      have h3 : ((_root_.minpoly F θ).natDegree : WithBot ℕ) = (_root_.minpoly F θ).degree :=
        (degree_eq_natDegree (minpoly.ne_zero (h.isIntegral_intermediateField hF))).symm
      have : (_root_.minpoly F θ).degree < (_root_.minpoly F θ).degree :=
        calc _ ≤ TF.degree := h1
          _ < G.natDegree := h2
          _ ≤ (_root_.minpoly F θ).natDegree := by exact_mod_cast hmin
          _ = _ := h3
      exact lt_irrefl _ this
  have hθ1 := h.valuation_le_one hA
  obtain ⟨l, hl1⟩ : ∃ l, w ((PD %ₘ G).coeff l) = 1 := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ l, w ((PD %ₘ G).coeff l) < 1 := fun l => lt_of_le_of_ne (hA _ (hModByMonicCoeffMem l)) (hcon l)
    have : w D < 1 := by
      rw [← hDv, eval_eq_sum_range]
      exact Valuation.map_sum_lt _ one_ne_zero fun l _ => by
        rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hθ1)) (hlt l)
    rw [hD1] at this
    exact lt_irrefl _ this
  have hc0 : (PD %ₘ G).coeff l ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hl1
    exact zero_ne_one hl1
  refine ⟨fun i => (PE i %ₘ G).coeff l / (PD %ₘ G).coeff l, fun i => ⟨_, hRE i l, _, hModByMonicCoeffMem l, hl1, rfl⟩, ?_⟩
  have e := hT0 l
  rw [hTc, sub_eq_zero] at e
  calc f = (f * (PD %ₘ G).coeff l) / (PD %ₘ G).coeff l := by field_simp
    _ = _ := by
      rw [e, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem mem_of_mem_adjoin {F : IntermediateField k Ω} (hF : ∀ f ∈ A, f ∈ F) (hA : ∀ f ∈ A, w f ≤ 1)
    (hmin : G.natDegree ≤ (_root_.minpoly F θ).natDegree) {f : Ω} (hf : f ∈ F)
    (H : f ∈ localizationAtCenterSubalgebra w (A ⊔ Algebra.adjoin (groundValuationRing k w) {θ})) : f ∈ localizationAtCenterSubalgebra w A := by
  obtain ⟨a, ha, e⟩ := h.memIdealSpan_of_memIdealSpan_adjoin hF hA hmin (ι := Unit) (z := fun _ => 1) (fun _ => F.one_mem) hf
    ⟨fun _ => f, fun _ => H, by simp⟩
  simp at e
  rw [e]
  exact ha ()

end IsHenselRoot

theorem IsImmediate.sameRationalRankResidueTrdeg {F L : IntermediateField k Ω} (hle : F ≤ L) (h : IsImmediate w F L) : SameRationalRankResidueTrdeg w F L := by
  unfold SameRationalRankResidueTrdeg rationalRank residueTrdeg
  refine ⟨congrArg sSup (Set.ext fun m => ⟨?_, ?_⟩), congrArg sSup (Set.ext fun m => ⟨?_, ?_⟩)⟩
  · rintro ⟨x, hx0, hx⟩
    refine ⟨fun i => ⟨(x i : Ω), hle (x i).2⟩, fun i h0 => hx0 i (by ext; simpa using congrArg Subtype.val h0),
      fun a γ hγ ha => hx a γ hγ ha⟩
  · rintro ⟨x, hx0, hx⟩
    have hne : ∀ i, (x i : Ω) ≠ 0 := fun i h0 => hx0 i (by ext; simpa using h0)
    choose c hc hcl using fun i => h (x i) (x i).2 (hne i)
    have hv : ∀ i, w (c i) = w (x i) := fun i =>
      Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hcl i)
    refine ⟨fun i => ⟨c i, hc i⟩, fun i h0 => ?_, fun a γ hγ ha => hx a γ hγ ?_⟩
    · have h1 : c i = 0 := congrArg Subtype.val h0
      have := hv i
      rw [h1, map_zero] at this
      exact hne i ((Valuation.zero_iff w).1 this.symm)
    · refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ha
      rw [restrictValuation_apply, restrictValuation_apply]
      exact congrArg (· ^ a i) (hv i).symm
  · rintro ⟨W, hW⟩
    refine ⟨fun i => ⟨(W i : Ω), hle (W i).2⟩, fun P hP1 hP2 => ?_⟩
    have := hW P hP1 hP2
    rw [restrictValuation_apply, coe_mvPolynomial_aeval] at this ⊢
    exact this
  · rintro ⟨W, hW⟩
    have hW' : ∀ P : MvPolynomial (Fin m) k, (∀ d, w (algebraMap k Ω (P.coeff d)) ≤ 1) →
        (∃ d, w (algebraMap k Ω (P.coeff d)) = 1) → w (MvPolynomial.aeval (fun i => (W i : Ω)) P) = 1 :=
      fun P h1 h2 => by
        have := hW P h1 h2
        rwa [restrictValuation_apply, coe_mvPolynomial_aeval] at this
    have hW1 : ∀ i, w (W i : Ω) = 1 := fun i => by
      have := hW' (MvPolynomial.X i)
        (fun d => by rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
        ⟨Finsupp.single i 1, by simp [MvPolynomial.coeff_X]⟩
      rwa [MvPolynomial.aeval_X] at this
    have hne : ∀ i, (W i : Ω) ≠ 0 := fun i h0 => by
      have := hW1 i
      rw [h0, map_zero] at this
      exact zero_ne_one this
    choose c hc hcl using fun i => h (W i) (W i).2 (hne i)
    have hv : ∀ i, w (c i) = 1 := fun i => by
      rw [← hW1 i]
      exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hcl i)
    refine ⟨fun i => ⟨c i, hc i⟩, fun P h1 h2 => ?_⟩
    rw [restrictValuation_apply, coe_mvPolynomial_aeval]
    have e1 := hW' P h1 h2
    have e2 := valuation_aeval_sub_lt_one (W := fun i => (W i : Ω)) (c := c) (fun i => (hW1 i).le) (fun i => (hv i).le)
      (fun i => by rw [← hW1 i]; exact hcl i) P h1
    show w (MvPolynomial.aeval c P) = 1
    rw [← e1]
    exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, e1]; exact e2)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
