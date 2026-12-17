import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselianRootExistence
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

theorem eq_of_eval_eq_zero_of_valuation_sub_lt_det (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsValuationLeOne w (G i)) (X X' : Fin n → Ω)
    (hX : ∀ j, w (X j) ≤ 1) (r : ℝ≥0) (hr : w (jacobianMatrix G X).det = r) (hr0 : r ≠ 0)
    (h0 : ∀ i, eval X (G i) = 0) (h0' : ∀ i, eval X' (G i) = 0) (hd : ∀ j, w (X' j - X j) < r) :
    X' = X := by
  set M := jacobianMatrix G X with hM
  have hML := valuation_det_le_one_and_adjugate_le_one w M (valuation_jacobianMatrix_le_one w G hG X hX)
  have hr1 : r ≤ 1 := hr ▸ hML.1
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  set δ : Fin n → Ω := X' - X with hδ
  set d := Finset.univ.sup fun j => w (δ j) with hddef
  have hdr : d < r := (Finset.sup_lt_iff hrpos).2 fun j _ => hd j
  have hd1 : d ≤ 1 := hdr.le.trans hr1
  have hδd : ∀ j, w (δ j) ≤ d := fun j => Finset.le_sup (f := fun j => w (δ j)) (Finset.mem_univ j)
  have hXX : X + δ = X' := by ext j; simp [hδ]
  have hT : ∀ i, w ((M.mulVec δ) i) ≤ d * d := fun i => by
    have h := valuation_taylor_remainder_le_mul w (G i) (hG i) X δ hX d hd1 hδd
    simp only [hXX, h0', h0, sub_zero, zero_sub, Valuation.map_neg] at h
    simpa [Matrix.mulVec, dotProduct, hM, jacobianMatrix] using h
  have hadj : M.adjugate.mulVec (M.mulVec δ) = M.det • δ := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hk : ∀ k, w (δ k) ≤ d * (d / r) := fun k => by
    have e : M.det * δ k = ∑ i, M.adjugate k i * (M.mulVec δ) i := by
      have := congrFun hadj k
      simpa [Matrix.mulVec, dotProduct] using this.symm
    have h1 : w (M.det * δ k) ≤ d * d := by
      rw [e]
      exact w.map_sum_le fun i _ => by
        rw [map_mul]; exact (mul_le_mul' (hML.2 k i) (hT i)).trans (by rw [one_mul])
    rw [map_mul, hr] at h1
    rw [mul_div_assoc', le_div_iff₀ hrpos, mul_comm]
    exact h1
  have hsup : d ≤ d * (d / r) := Finset.sup_le fun k _ => hk k
  have hd0 : d = 0 := by
    by_contra hne
    have : d * (d / r) < d :=
      mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hne) ((div_lt_one hrpos).2 hdr)
    exact absurd hsup (not_le.2 this)
  funext j
  have := hδd j
  rw [hd0, le_zero_iff, Valuation.zero_iff, hδ, Pi.sub_apply, sub_eq_zero] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

theorem henselNewtonMultivariate_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w) (hHBasic : HenselizationIsImmediateField k Ω w) :
    HenselNewtonMultivariate k Ω w := by
  intro F n G X₀ J hG hX₀ hJ hsmall
  obtain ⟨⟨E, hEF⟩, -, -, hrest⟩ := hHBasic F
  have hEE : henselization w E = E := (hrest E hEF).2.1
  have hmem : ∀ x, x ∈ henselization w F ↔ x ∈ E := fun x => by rw [← hEF]; rfl
  have hG' : ∀ i, CoeffsValuationLeOne w (G i) := fun i => (coeffsValuationLeOne_iff w).2 fun d => (hG i d).2
  have hGE : ∀ i d, (G i).coeff d ∈ E := fun i d => (hmem _).1 (hG i d).1
  have hJ' : J = (jacobianMatrix G X₀).det := hJ
  set r := w J with hrdef
  have hr0 : r ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hrdef, hJ', Matrix.det_isEmpty, map_one] at h0; exact one_ne_zero h0
    · have := hsmall ⟨0, hn⟩; rw [h0] at this; simp at this
  have hrpos : 0 < r := pos_iff_ne_zero.2 hr0
  set ε0 := Finset.univ.sup fun i => w (eval X₀ (G i)) with hε0
  have hε0r : ε0 < r * r := (Finset.sup_lt_iff (by positivity)).2 fun i _ => by
    have := hsmall i; rwa [sq] at this
  set t := ε0 / (r * r) with htdef
  have ht : t < 1 := (div_lt_one (by positivity)).2 hε0r
  have hrt : r * (r * t) = ε0 := by rw [htdef]; field_simp
  have hg0 : ∀ i, w (eval X₀ (G i)) ≤ r * (r * t) := fun i => by
    rw [hrt]; exact Finset.le_sup (f := fun i => w (eval X₀ (G i))) (Finset.mem_univ i)
  obtain ⟨X, hXE, hXG, hXd⟩ := exists_root_mem_of_henselization_eq w E hEE G hG' hGE X₀ (fun j => (hX₀ j).2)
    (fun j => (hmem _).1 (hX₀ j).1) r t (by rw [hrdef, hJ']) hr0 ht hg0
  have hrt1 : r * t < r := mul_lt_of_lt_one_right hrpos ht
  have hr1 : r ≤ 1 := by
    rw [hrdef, hJ']; exact (valuation_det_le_one_and_adjugate_le_one w _ (valuation_jacobianMatrix_le_one w G hG' X₀ fun j => (hX₀ j).2)).1
  refine ⟨X, fun j => (hmem _).2 (hXE j), hXG, fun j => (hXd j).trans_lt hrt1, ?_, ?_⟩
  · intro δ hδ j
    calc w (X j - X₀ j) * r ≤ r * t * r := mul_le_mul' (hXd j) le_rfl
      _ = ε0 := by rw [← hrt]; ring
      _ ≤ δ := Finset.sup_le fun i _ => hδ i
  · intro X' hX' hX'd
    have hXle : ∀ j, w (X j) ≤ 1 := fun j => by
      have e : X j = (X j - X₀ j) + X₀ j := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le ((hXd j).trans (hrt1.le.trans hr1)) (hX₀ j).2)
    have hdetX : w (jacobianMatrix G X).det = r := by
      have h := valuation_det_jacobianMatrix_add_sub_le w G hG' X₀ (X - X₀) (fun j => (hX₀ j).2) (r * t) (hrt1.le.trans hr1)
        (fun j => hXd j)
      rw [add_sub_cancel, ← hJ'] at h
      exact w.map_eq_of_sub_lt (h.trans_lt hrt1)
    refine eq_of_eval_eq_zero_of_valuation_sub_lt_det w G hG' X X' hXle r hdetX hr0 hXG hX' fun j => ?_
    have e : X' j - X j = (X' j - X₀ j) - (X j - X₀ j) := by ring
    rw [e]
    exact (w.map_sub _ _).trans_lt (max_lt (hX'd j) ((hXd j).trans_lt hrt1))

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
