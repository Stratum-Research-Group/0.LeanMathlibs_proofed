import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def gaussNorm (g : ValuedGround kk) {d : ℕ} (P : MvPolynomial (Fin d) g.Eb) : ℝ≥0 := P.support.sup fun e => g.vE (P.coeff e)

theorem valuation_aeval_eq_gaussNorm (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W : Fin d → K)
    (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) (P : MvPolynomial (Fin d) g.Eb) : w (MvPolynomial.aeval W P) = gaussNorm g P := by
  classical
  by_cases hP : P = 0
  · simp [hP, gaussNorm]
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun e => g.vE (P.coeff e)) hne
  set c : g.Eb := P.coeff d₀ with hc
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hvc : 0 < g.vE c := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hc0
  have hN : gaussNorm g P = g.vE c := le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun e => g.vE (P.coeff e)) hd₀)
  set Q' : MvPolynomial (Fin d) g.Eb := MvPolynomial.C c⁻¹ * P with hQ'
  have hcoef : ∀ e, Q'.coeff e = c⁻¹ * P.coeff e := fun e => by rw [hQ', MvPolynomial.coeff_C_mul]
  have hle : ∀ e, g.vE (Q'.coeff e) ≤ 1 := by
    intro e
    rw [hcoef, map_mul, map_inv₀]
    by_cases hd : e ∈ P.support
    · rw [inv_mul_le_iff₀ hvc, mul_one]; exact hmax e hd
    · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  have h1 : ∃ e, g.vE (Q'.coeff e) = 1 := ⟨d₀, by rw [hcoef, ← hc, inv_mul_cancel₀ hc0, map_one]⟩
  have hv1 := hW Q' hle h1
  have hQQ : P = MvPolynomial.C c * Q' := by
    rw [hQ', ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, MvPolynomial.C_1, one_mul]
  rw [hN, hQQ, map_mul, MvPolynomial.aeval_C, map_mul, hv1, mul_one, hw]

theorem eq_zero_of_gaussNorm_eq_zero {d : ℕ} {P : MvPolynomial (Fin d) g.Eb} (h : gaussNorm g P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP
  obtain ⟨e, he⟩ := hne
  have h1 : g.vE (P.coeff e) ≤ gaussNorm g P := Finset.le_sup (f := fun e => g.vE (P.coeff e)) he
  rw [h, nonpos_iff_eq_zero, map_eq_zero] at h1
  exact MvPolynomial.mem_support_iff.1 he h1

theorem algebraicIndependent_of_isResidueAlgIndependent (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W : Fin d → K)
    (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) : AlgebraicIndependent g.Eb W := by
  rw [algebraicIndependent_iff]
  intro P hP
  have := valuation_aeval_eq_gaussNorm w hw W hW P
  rw [hP, map_zero] at this
  exact eq_zero_of_gaussNorm_eq_zero this.symm

theorem valuation_prod_pow_le_one (w : Valuation K ℝ≥0) {d : ℕ} (W : Fin d → K) (hW : ∀ i, w (W i) ≤ 1) (e : Fin d →₀ ℕ) :
    w (∏ i, W i ^ e i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hW i) _

theorem valuation_aeval_lt_one_of_coeff_lt_one (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W : Fin d → K)
    (hW : ∀ i, w (W i) ≤ 1) (P : MvPolynomial (Fin d) g.Eb) (hP : ∀ e, g.vE (P.coeff e) < 1) :
    w (MvPolynomial.aeval W P) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_lt w one_ne_zero fun e _ => ?_
  rw [map_mul, hw]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_prod_pow_le_one w W hW e)) (hP e)

def AreCloseModMaximalIdeal (w : Valuation K ℝ≥0) (x y : K) : Prop := w x ≤ 1 ∧ w y ≤ 1 ∧ w (x - y) < 1

theorem AreCloseModMaximalIdeal.mul {w : Valuation K ℝ≥0} {x y x' y' : K} (h : AreCloseModMaximalIdeal w x y) (h' : AreCloseModMaximalIdeal w x' y') : AreCloseModMaximalIdeal w (x * x') (y * y') := by
  refine ⟨by rw [map_mul]; exact mul_le_one' h.1 h'.1, by rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1, ?_⟩
  have e : x * x' - y * y' = (x - y) * x' + y * (x' - y') := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h'.1) h.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.2.1) h'.2.2

theorem AreCloseModMaximalIdeal.one (w : Valuation K ℝ≥0) : AreCloseModMaximalIdeal w 1 1 := ⟨by simp, by simp, by simp⟩

theorem AreCloseModMaximalIdeal.pow {w : Valuation K ℝ≥0} {x y : K} (h : AreCloseModMaximalIdeal w x y) (n : ℕ) : AreCloseModMaximalIdeal w (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using AreCloseModMaximalIdeal.one w
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem AreCloseModMaximalIdeal.prod {w : Valuation K ℝ≥0} {ι : Type*} (s : Finset ι) (x y : ι → K) (h : ∀ i ∈ s, AreCloseModMaximalIdeal w (x i) (y i)) :
    AreCloseModMaximalIdeal w (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AreCloseModMaximalIdeal.one w
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem valuation_aeval_sub_aeval_lt_one (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W W' : Fin d → K)
    (h : ∀ i, AreCloseModMaximalIdeal w (W i) (W' i)) (P : MvPolynomial (Fin d) g.Eb) (hP : ∀ e, g.vE (P.coeff e) ≤ 1) :
    w (MvPolynomial.aeval W P - MvPolynomial.aeval W' P) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun e _ => ?_
  rw [← mul_sub, map_mul, hw]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hP e)) (AreCloseModMaximalIdeal.prod _ _ _ fun i _ => (h i).pow (e i)).2.2

theorem valuation_eq_one_of_sub_lt_one {w : Valuation K ℝ≥0} {x y : K} (hx : w x = 1) (h : w (x - y) < 1) : w y = 1 := by
  have e : y = x + -(x - y) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [Valuation.map_neg, hx]; exact h), hx]

theorem valuation_eq_one_of_isResidueAlgIndependent (w : Valuation K ℝ≥0) {d : ℕ} (W : Fin d → K) (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) (i : Fin d) : w (W i) = 1 := by
  classical
  have := hW (MvPolynomial.X i) (fun e => by
    rw [MvPolynomial.coeff_X']; split_ifs <;> simp) ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
  simpa using this

theorem isResidueAlgIndependent_of_sub_lt_one (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W W' : Fin d → K)
    (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) (h : ∀ i, w (W i - W' i) < 1) : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W' := by
  intro P hle h1
  refine valuation_eq_one_of_sub_lt_one (hW P hle h1) (valuation_aeval_sub_aeval_lt_one w hw W W' (fun i => ?_) P hle)
  have h1 := valuation_eq_one_of_isResidueAlgIndependent w W hW i
  exact ⟨h1.le, (valuation_eq_one_of_sub_lt_one h1 (h i)).le, h i⟩

theorem isResidueAlgIndependent_of_map_algebraMap (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {d : ℕ} (W : Fin d → K)
    (hW : ∀ i, w (W i) ≤ 1)
    (h : ∀ Q : MvPolynomial (Fin d) kk, Q ≠ 0 → w (MvPolynomial.aeval W (MvPolynomial.map (algebraMap kk g.Eb) Q)) = 1) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W := by
  classical
  intro P hle ⟨d₀, hd₀⟩
  choose c hc using fun e => g.res (P.coeff e) (hle e)
  set Q : MvPolynomial (Fin d) kk := ∑ e ∈ P.support, MvPolynomial.monomial e (c e) with hQ
  have hcoef : ∀ e, Q.coeff e = if e ∈ P.support then c e else 0 := fun e => by
    rw [hQ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hd₀s : d₀ ∈ P.support := MvPolynomial.mem_support_iff.2 fun e => by rw [e, map_zero] at hd₀; exact zero_ne_one hd₀
  have hQ0 : Q ≠ 0 := fun e => by
    have h1 := hcoef d₀
    rw [e, if_pos hd₀s, MvPolynomial.coeff_zero_apply] at h1
    have h2 := hc d₀
    rw [← h1, map_zero, sub_zero, hd₀] at h2
    exact lt_irrefl _ h2
  have hD : ∀ e, g.vE ((MvPolynomial.map (algebraMap kk g.Eb) Q - P).coeff e) < 1 := fun e => by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, hcoef]
    split_ifs with he
    · rw [← Valuation.map_neg, neg_sub]; exact hc e
    · rw [MvPolynomial.notMem_support_iff.1 he]; simp
  refine valuation_eq_one_of_sub_lt_one (h Q hQ0) ?_
  rw [← map_sub]
  exact valuation_aeval_lt_one_of_coeff_lt_one w hw W hW _ hD

end Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
