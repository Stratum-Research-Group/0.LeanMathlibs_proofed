import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MultiplicativeWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

lemma nonempty_monomialOrder [Finite σ] : Nonempty (MonomialOrder.{0, 0} σ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact ⟨MonomialOrder.lex⟩

lemma eq_and_eq_of_add_eq_of_toSyn_le (m : MonomialOrder.{0, 0} σ) {p q d e : σ →₀ ℕ} (hpq : p + q = d + e)
    (hp : m.toSyn p ≤ m.toSyn d) (hq : m.toSyn q ≤ m.toSyn e) : p = d ∧ q = e := by
  have h1 : m.toSyn p + m.toSyn q = m.toSyn d + m.toSyn e := by rw [← map_add, ← map_add, hpq]
  have h2 : m.toSyn p + m.toSyn e = m.toSyn d + m.toSyn e := by
    apply le_antisymm (add_le_add hp le_rfl)
    calc m.toSyn d + m.toSyn e = m.toSyn p + m.toSyn q := h1.symm
      _ ≤ m.toSyn p + m.toSyn e := add_le_add le_rfl hq
  rw [← map_add, ← map_add] at h2
  have h3 : p = d := add_right_cancel (m.toSyn.injective h2)
  subst h3
  exact ⟨rfl, add_left_cancel hpq⟩

lemma toSyn_add_le_add (m : MonomialOrder.{0, 0} σ) {p q d e : σ →₀ ℕ}
    (hp : m.toSyn p ≤ m.toSyn d) (hq : m.toSyn q ≤ m.toSyn e) : m.toSyn (p + q) ≤ m.toSyn (d + e) := by
  rw [map_add, map_add]; exact add_le_add hp hq

def IsWeightedLeadingTerm (w : SeminormPoint vk K) (W : (σ →₀ ℕ) → ℝ) (m : MonomialOrder.{0, 0} σ) (F : MvPowerSeries σ K) (A : ℝ)
    (d₀ : σ →₀ ℕ) : Prop :=
  (∀ d, w.v (coeff d F) * W d ≤ A) ∧ w.v (coeff d₀ F) * W d₀ = A ∧
    ∀ d, m.toSyn d₀ < m.toSyn d → w.v (coeff d F) * W d < A

lemma mul_lt_mul_of_lt_or_lt {x y A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A) (hyB : y ≤ B) (hA : 0 < A) (hB : 0 < B)
    (h : x < A ∨ y < B) : x * y < A * B := by
  rcases h with h | h
  · calc x * y ≤ x * B := mul_le_mul_of_nonneg_left hyB hx
      _ < A * B := mul_lt_mul_of_pos_right h hB
  · calc x * y ≤ A * y := mul_le_mul_of_nonneg_right hxA hy
      _ < A * B := mul_lt_mul_of_pos_left h hA

lemma toFun_coeff_mul_mul_weight_lt (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) {A B : ℝ} {d₀ e₀ : σ →₀ ℕ} (hLF : IsWeightedLeadingTerm w W m F A d₀)
    (hLG : IsWeightedLeadingTerm w W m G B e₀) (hA : 0 < A) (hB : 0 < B) (p : (σ →₀ ℕ) × (σ →₀ ℕ))
    (h : m.toSyn d₀ < m.toSyn p.1 ∨ m.toSyn e₀ < m.toSyn p.2) :
    w.v (coeff p.1 F * coeff p.2 G) * W (p.1 + p.2) < A * B := by
  rw [w.mul _ (hF _) _ (hG _), hW.2.2]
  have := mul_lt_mul_of_lt_or_lt (mul_nonneg (w.nonneg _) (hW.2.1 p.1)) (mul_nonneg (w.nonneg _) (hW.2.1 p.2))
    (hLF.1 p.1) (hLG.1 p.2) hA hB (h.imp (hLF.2.2 _) (hLG.2.2 _))
  calc w.v (coeff p.1 F) * w.v (coeff p.2 G) * (W p.1 * W p.2)
      = (w.v (coeff p.1 F) * W p.1) * (w.v (coeff p.2 G) * W p.2) := by ring
    _ < A * B := this

lemma isWeightedLeadingTerm_mul (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) {A B : ℝ} {d₀ e₀ : σ →₀ ℕ} (hLF : IsWeightedLeadingTerm w W m F A d₀)
    (hLG : IsWeightedLeadingTerm w W m G B e₀) (hA : 0 < A) (hB : 0 < B) : IsWeightedLeadingTerm w W m (F * G) (A * B) (d₀ + e₀) := by
  classical
  refine ⟨toFun_coeff_mul_weight_le w hW hF hG hA.le hB.le hLF.1 hLG.1, ?_, ?_⟩
  · have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hlead : w.v (coeff d₀ F * coeff e₀ G) * W (d₀ + e₀) = A * B := by
      rw [w.mul _ (hF _) _ (hG _), hW.2.2, ← hLF.2.1, ← hLG.2.1]; ring
    have hrest : w.v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), coeff p.1 F * coeff p.2 G)
        * W (d₀ + e₀) < A * B := by
      refine toFun_sum_mul_lt w _ _ (fun p _ => mul_mem (hF _) (hG _)) (hW.2.1 _) (mul_pos hA hB) ?_
      intro p hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := toFun_coeff_mul_mul_weight_lt w hW m hF hG hLF hLG hA hB p ?_
      · rwa [hp.2] at h
      by_contra hc
      push Not at hc
      have := eq_and_eq_of_add_eq_of_toSyn_le m hp.2 hc.1 hc.2
      exact hp.1 (Prod.ext this.1 this.2)
    have hlt : w.v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), coeff p.1 F * coeff p.2 G)
        < w.v (coeff d₀ F * coeff e₀ G) := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc (hW.2.1 (d₀ + e₀))
      linarith
    rw [toFun_add_eq_of_lt w (mul_mem (hF _) (hG _)) (sum_mem fun p _ => mul_mem (hF _) (hG _)) hlt, hlead]
  · intro c hc
    rw [coeff_mul]
    refine toFun_sum_mul_lt w _ _ (fun p _ => mul_mem (hF _) (hG _)) (hW.2.1 _) (mul_pos hA hB) ?_
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := toFun_coeff_mul_mul_weight_lt w hW m hF hG hLF hLG hA hB p ?_
    · rwa [hp] at h
    by_contra h'
    push Not at h'
    have := toSyn_add_le_add m h'.1 h'.2
    rw [hp] at this
    exact absurd hc (not_lt.mpr this)

lemma isWeightedLeadingTerm_one (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) :
    IsWeightedLeadingTerm w W m (1 : MvPowerSeries σ K) 1 0 := by
  classical
  refine ⟨fun d => ?_, by simp [coeff_one, w.one, hW.1], fun d hd => ?_⟩
  · rw [coeff_one]; split_ifs with h
    · subst h; simp [w.one, hW.1]
    · simp [toFun_zero]
  · have : d ≠ 0 := by rintro rfl; exact lt_irrefl _ hd
    simp [coeff_one, this, toFun_zero]

lemma isWeightedLeadingTerm_pow (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) {A : ℝ} {d₀ : σ →₀ ℕ} (hL : IsWeightedLeadingTerm w W m F A d₀) (hA : 0 < A) (n : ℕ) :
    IsWeightedLeadingTerm w W m (F ^ n) (A ^ n) (n • d₀) := by
  induction n with
  | zero => simpa using isWeightedLeadingTerm_one w hW m
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact isWeightedLeadingTerm_mul w hW m (hasCoeffsIn_pow w hF n) hF ih hL (pow_pos hA n) hA

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
