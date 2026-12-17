import Foliation.Statement.CodimOneInputsLocalToGlobal
import Foliation.Curves.LocalToGlobal.HenselChartRing
import Foliation.AllRanks.Local.GradedData.GradedSetting
import Foliation.CodimOne.CurvesInputs.EvAndResElementary

universe u

namespace Foliation.AllRanks.Local.GradedData.EvalLiftAlgebra

open Curves.LocalToGlobal StrictHenselianSetting Foliation.Statement Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem ev_zero (hS : S.IsStandardRings) : S.residueEval 0 = 0 := by simpa using hS.residueEval_algebraMap 0

theorem ev_one (hS : S.IsStandardRings) : S.residueEval 1 = 1 := by simpa using hS.residueEval_algebraMap 1

theorem ev_neg_one (hS : S.IsStandardRings) : S.residueEval (-1) = -1 := by simpa using hS.residueEval_algebraMap (-1)

theorem ev_neg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_mul (-1) (S.strictHenselization.neg_mem S.strictHenselization.one_mem) a ha
  rw [ev_neg_one hS] at h
  simpa using h

theorem ev_sub (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), ev_neg hS hb, ← sub_eq_add_neg]

theorem ev_pow (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) (n : ℕ) : S.residueEval (a ^ n) = S.residueEval a ^ n := by
  induction n with
  | zero => simpa using EvalLiftAlgebra.ev_one hS
  | succ n ih => rw [pow_succ, hS.residueEval_mul _ (S.strictHenselization.pow_mem ha n) _ ha, ih, pow_succ]

theorem ev_sum (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvalLiftAlgebra.ev_zero hS
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hf i (Finset.mem_insert_self i s)) _
        (Subalgebra.sum_mem _ (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem up_spec (h1 : CoefficientFieldLifts S) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a :=
  Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up h1 ha

theorem ev_injOn_liftFieldAlgClosure (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem up_ev (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval h) = h := by
  have := EvalLiftAlgebra.up_spec h1 (hS.residueEval_mem h hh.1)
  exact EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 this.1 hh this.2

theorem ev_inv_of_mem_liftFieldAlgClosure (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp [EvalLiftAlgebra.ev_zero hS]
  · have hi := inv_mem_liftFieldAlgClosure''' h1 ha
    have h := hS.residueEval_mul a ha.1 a⁻¹ hi.1
    rw [mul_inv_cancel₀ h0, EvalLiftAlgebra.ev_one hS] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem up_add (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  have hab := EvalLiftAlgebra.up_spec h1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  have hA := EvalLiftAlgebra.up_spec h1 ha; have hB := EvalLiftAlgebra.up_spec h1 hb
  refine EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 hab.1 (add_mem_liftFieldAlgClosure'' h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_add _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem up_mul (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  have hab := EvalLiftAlgebra.up_spec h1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  have hA := EvalLiftAlgebra.up_spec h1 ha; have hB := EvalLiftAlgebra.up_spec h1 hb
  refine EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 hab.1 (mul_mem_liftFieldAlgClosure'' h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_mul _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem up_one (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.residueEvalInv 1 = 1 := by
  have h := EvalLiftAlgebra.up_spec h1 (algClosureInCompletion S.residueField).one_mem
  exact EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 h.1 (one_mem_liftFieldAlgClosure'' h1) (by rw [h.2, EvalLiftAlgebra.ev_one hS])

theorem up_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.residueEvalInv 0 = 0 := by
  have h := EvalLiftAlgebra.up_spec h1 (algClosureInCompletion S.residueField).zero_mem
  exact EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 h.1 (zero_mem_liftFieldAlgClosure'' h1) (by rw [h.2, EvalLiftAlgebra.ev_zero hS])

theorem up_inv (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  have hi := EvalLiftAlgebra.up_spec h1 ((algClosureInCompletion S.residueField).inv_mem ha)
  have hA := EvalLiftAlgebra.up_spec h1 ha
  refine EvalLiftAlgebra.ev_injOn_liftFieldAlgClosure h1 hi.1 (inv_mem_liftFieldAlgClosure''' h1 hA.1) ?_
  rw [hi.2, ev_inv_of_mem_liftFieldAlgClosure h1 hS hA.1, hA.2]

theorem up_ne_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro e
  have := (EvalLiftAlgebra.up_spec h1 ha).2
  rw [e, EvalLiftAlgebra.ev_zero hS] at this
  exact h0 this.symm

theorem xpow_zero (hS : S.IsStandardRings) : S.frame.valuePow 0 = 1 := by
  have hF := hS.frame_standard.2
  have h0 : (0 : ℝ) ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).zero_mem
  have e := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at e
  have hne := hF.valuePow_ne_zero 0 h0
  have : S.frame.valuePow 0 * (S.frame.valuePow 0 - 1) = 0 := by rw [mul_sub, ← e]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · exact sub_eq_zero.1 h

theorem xpowLift_add (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b := by
  have hF := hS.frame_standard.2
  unfold liftedMonomial
  rw [hF.valuePow_add a ha b hb, EvalLiftAlgebra.up_mul h1 hS (hF.valuePow_mem a ha) (hF.valuePow_mem b hb)]

theorem xpowLift_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial; rw [xpow_zero hS, EvalLiftAlgebra.up_one h1 hS]

theorem xpowLift_ne_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial a ≠ 0 :=
  EvalLiftAlgebra.up_ne_zero h1 hS (hS.frame_standard.2.valuePow_mem a ha) (hS.frame_standard.2.valuePow_ne_zero a ha)

theorem xpowLift_neg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-a) = (S.liftedMonomial a)⁻¹ := by
  have e := EvalLiftAlgebra.xpowLift_add h1 hS ((divisibleValueGroup S.residueField).neg_mem ha) ha
  rw [neg_add_cancel, EvalLiftAlgebra.xpowLift_zero h1 hS] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem xpowLift_sub (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a - b) = S.liftedMonomial a / S.liftedMonomial b := by
  rw [sub_eq_add_neg, EvalLiftAlgebra.xpowLift_add h1 hS ha ((divisibleValueGroup S.residueField).neg_mem hb), EvalLiftAlgebra.xpowLift_neg h1 hS hb, div_eq_mul_inv]

theorem lat_le_divisibleValueGroup {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup S.residueField := by
  intro γ hγ
  have : c.lattice ≤ (divisibleValueGroup S.residueField).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact this hγ

theorem up_mem_R (h1 : CoefficientFieldLifts S) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) {a : Ω} (haK : a ∈ algClosureInCompletion S.residueField)
    (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartScaledHenselization c M := by
  have := EvalLiftAlgebra.up_spec h1 haK
  exact chartRing_subset_henselRing c M ⟨this.1, by rw [this.2]; exact ha⟩

theorem inv_mem_R_of_not_norm_ev_lt_one (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartScaledHenselization c M)
    (h1 : ¬ ‖S.residueEval x‖ < 1) : x ≠ 0 ∧ x⁻¹ ∈ S.chartScaledHenselization c M := by
  obtain ⟨hH, hmax⟩ := henselRing_isHenselianLocalAt hD5 hc hM
  have hu : IsUnit (⟨x, hx⟩ : S.chartScaledHenselization c M) := by
    by_contra hn
    have : (⟨x, hx⟩ : S.chartScaledHenselization c M) ∈ IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) := hn
    exact h1 ((hmax _).1 this)
  obtain ⟨w, hw⟩ := hu
  have h2 : (((w : S.chartScaledHenselization c M) * ((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M) : S.chartScaledHenselization c M) : E) = 1 := by
    rw [w.mul_inv]; rfl
  rw [hw] at h2
  have hx' : x * (((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M) : E) = 1 := h2
  have hx0 : x ≠ 0 := by intro e; rw [e, zero_mul] at hx'; exact zero_ne_one hx'
  refine ⟨hx0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hx']
  exact ((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M).2

end Foliation.AllRanks.Local.GradedData.EvalLiftAlgebra
