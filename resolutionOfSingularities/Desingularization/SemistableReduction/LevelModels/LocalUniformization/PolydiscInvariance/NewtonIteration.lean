import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HenselizationField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RootsInUnitBall
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_derivative_le_one {G : Polynomial Ω} (hc : ∀ i, ‖G.coeff i‖ ≤ 1) (i : ℕ) : ‖(derivative G).coeff i‖ ≤ 1 := by
  rw [coeff_derivative, norm_mul]
  exact mul_le_one₀ (hc _) (norm_nonneg _) (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one Ω (i + 1))

theorem norm_eval_add_sub_eval_le {H : Polynomial Ω} (hc : ∀ i, ‖H.coeff i‖ ≤ 1) {x h : Ω} (hx : ‖x‖ ≤ 1)
    (hh : ‖h‖ ≤ 1) : ‖H.eval (x + h) - H.eval x‖ ≤ ‖h‖ := by
  set T := taylor x H
  have hT := IsometricAutomorphisms.norm_taylor_coeff_le_one hc hx
  have hev : H.eval (x + h) = T.eval h := by rw [taylor_eval, add_comm]
  rw [hev, eval_eq_sum_range' (n := T.natDegree + 1) (by omega), Finset.sum_range_succ', pow_zero, mul_one,
    taylor_coeff_zero, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (by positivity) (hT _)).trans ?_
  exact pow_le_of_le_one (norm_nonneg _) hh (by omega)

theorem norm_eval_add_sub_taylor_le_sq {G : Polynomial Ω} (hc : ∀ i, ‖G.coeff i‖ ≤ 1) {x h : Ω} (hx : ‖x‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    ‖G.eval (x + h) - G.eval x - (derivative G).eval x * h‖ ≤ ‖h‖ ^ 2 := by
  set T := taylor x G
  have hT := IsometricAutomorphisms.norm_taylor_coeff_le_one hc hx
  have hev : G.eval (x + h) = T.eval h := by rw [taylor_eval, add_comm]
  rw [hev, eval_eq_sum_range' (n := T.natDegree + 2) (by omega), Finset.sum_range_succ', Finset.sum_range_succ',
    taylor_coeff_zero, taylor_coeff_one]
  calc _ = ‖∑ i ∈ Finset.range T.natDegree, T.coeff (i + 1 + 1) * h ^ (i + 1 + 1)‖ := by congr 1; ring
    _ ≤ ‖h‖ ^ 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (hT _)).trans ?_
      exact pow_le_pow_of_le_one (norm_nonneg _) hh (by omega)

theorem newton_norm_sub_root_le_sq {G : Polynomial Ω} (hc : ∀ i, ‖G.coeff i‖ ≤ 1) {t x : Ω} (ht : ‖t‖ ≤ 1)
    (hr : G.eval t = 0) (hd : ‖(derivative G).eval t‖ = 1) (hx : ‖x - t‖ < 1) :
    ‖(derivative G).eval x‖ = 1 ∧ ‖x - G.eval x / (derivative G).eval x - t‖ ≤ ‖x - t‖ ^ 2 := by
  have hx1 : ‖x‖ ≤ 1 := by
    have : x = t + (x - t) := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht hx.le)
  have hD : ‖(derivative G).eval x - (derivative G).eval t‖ ≤ ‖x - t‖ := by
    have := norm_eval_add_sub_eval_le (norm_coeff_derivative_le_one hc) ht (h := x - t) hx.le
    rwa [add_sub_cancel] at this
  have hD1 : ‖(derivative G).eval x‖ = 1 := by
    rw [← hd]
    refine norm_eq_of_norm_sub_lt ?_
    rw [hd, ← norm_neg, neg_sub]; exact hD.trans_lt hx
  have hD0 : (derivative G).eval x ≠ 0 := by intro h; rw [h, norm_zero] at hD1; exact zero_ne_one hD1
  refine ⟨hD1, ?_⟩
  have hT := norm_eval_add_sub_taylor_le_sq hc hx1 (h := t - x) (by rw [norm_sub_rev]; exact hx.le)
  rw [add_sub_cancel, hr] at hT
  have e : x - G.eval x / (derivative G).eval x - t =
      (0 - G.eval x - (derivative G).eval x * (t - x)) / (derivative G).eval x := by
    field_simp; ring
  rw [e, norm_div, hD1, div_one, norm_sub_rev x t]; exact hT

noncomputable def newtonSeq (G : Polynomial Ω) (x₀ : Ω) : ℕ → Ω
  | 0 => x₀
  | n + 1 => newtonSeq G x₀ n - G.eval (newtonSeq G x₀ n) / (derivative G).eval (newtonSeq G x₀ n)

theorem isLimitOfElements_of_simple_root {F : IntermediateField k Ω} {G : Polynomial Ω} (hCoeffMem : ∀ i, G.coeff i ∈ F)
    (hc : ∀ i, ‖G.coeff i‖ ≤ 1) {t x₀ : Ω} (ht : ‖t‖ ≤ 1) (hr : G.eval t = 0)
    (hd : ‖(derivative G).eval t‖ = 1) (hx₀ : x₀ ∈ F) (hlt : ‖x₀ - t‖ < 1) : IsLimitOfElements F t := by
  set c := ‖x₀ - t‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have key : ∀ n, newtonSeq G x₀ n ∈ F ∧ ‖newtonSeq G x₀ n - t‖ ≤ c ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨hx₀, by simp [newtonSeq, c]⟩
    | succ n ih =>
      obtain ⟨hm, hb⟩ := ih
      have hlt' : ‖newtonSeq G x₀ n - t‖ < 1 :=
        hb.trans_lt ((pow_le_of_le_one hc0 hlt.le (by positivity)).trans_lt hlt)
      obtain ⟨-, hs⟩ := newton_norm_sub_root_le_sq hc ht hr hd hlt'
      refine ⟨?_, ?_⟩
      · show newtonSeq G x₀ n - _ / _ ∈ F
        exact sub_mem hm (div_mem (IsometricAutomorphisms.eval_mem_subalgebra F.toSubalgebra hCoeffMem hm)
          (IsometricAutomorphisms.derivative_eval_mem_subalgebra F.toSubalgebra hCoeffMem hm))
      · show ‖newtonSeq G x₀ n - _ / _ - t‖ ≤ _
        refine hs.trans ?_
        calc _ ≤ (c ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
          _ = c ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨newtonSeq G x₀ n, (key n).1, ?_⟩
  rw [norm_sub_rev]
  refine ((key n).2.trans (pow_le_pow_of_le_one hc0 hlt.le (Nat.lt_two_pow_self).le)).trans_lt hn

theorem isSeparable_of_derivative_eval_ne_zero {F : IntermediateField k Ω} {G : Polynomial Ω} (hCoeffMem : ∀ i, G.coeff i ∈ F) {t : Ω}
    (hr : G.eval t = 0) (hd : (derivative G).eval t ≠ 0) : IsSeparable F t := by
  have hc : (G.coeffs : Set Ω) ⊆ F.toSubring := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hCoeffMem n
  set r : Polynomial F := G.toSubring F.toSubring hc
  have hr' : r.map (algebraMap F Ω) = G := G.map_toSubring F.toSubring hc
  have hne : r ≠ 0 := by
    rintro h; rw [h, Polynomial.map_zero] at hr'; rw [← hr'] at hd; simp at hd
  have h0 : aeval t r = 0 := by rw [aeval_def, ← eval_map, hr', hr]
  have hint : IsIntegral F t := (show IsAlgebraic F t from ⟨r, hne, h0⟩).isIntegral
  show (minpoly F t).Separable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hder
  obtain ⟨q, hq⟩ := minpoly.dvd F t h0
  apply hd
  rw [← hr', derivative_map, eval_map, ← aeval_def, hq, derivative_mul, hder, zero_mul, zero_add, map_mul,
    minpoly.aeval, zero_mul]

theorem mem_henselization_of_simple_root {F : IntermediateField k Ω} {G : Polynomial Ω} (hCoeffMem : ∀ i, G.coeff i ∈ F)
    (hc : ∀ i, ‖G.coeff i‖ ≤ 1) {t x₀ : Ω} (ht : ‖t‖ ≤ 1) (hr : G.eval t = 0)
    (hd : ‖(derivative G).eval t‖ = 1) (hx₀ : x₀ ∈ F) (hlt : ‖x₀ - t‖ < 1) : t ∈ henselization (normValuation Ω) F :=
  mem_henselization_iff.2 ⟨isSeparable_of_derivative_eval_ne_zero hCoeffMem hr (by intro h; rw [h, norm_zero] at hd; exact zero_ne_one hd),
    isLimitOfElements_of_simple_root hCoeffMem hc ht hr hd hx₀ hlt⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
