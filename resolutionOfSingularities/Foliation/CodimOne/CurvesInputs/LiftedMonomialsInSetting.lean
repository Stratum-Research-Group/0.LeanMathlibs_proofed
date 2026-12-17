import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem StrictHenselianSetting.subset_henselizationIn_ringPart (O : Subalgebra k E) (P C : Set E) : C ⊆ henselizationIn O P C := by
  intro x hx
  rw [henselizationIn, SetLike.mem_coe, Algebra.mem_sInf]
  intro H hH
  exact hH.2.1 hx

section

variable {S : StrictHenselianSetting k Ω E}

theorem StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := h1.2.2.2.2.2.1 a ha
  have : S.residueEvalInv a = hex.choose := by
    unfold residueEvalInv
    exact dif_pos hex
  rw [this]
  exact hex.choose_spec

theorem StrictHenselianSetting.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem StrictHenselianSetting.up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval h) = h := by
  have := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (hS.residueEval_mem h hh.1)
  exact eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 this.1 hh this.2

theorem StrictHenselianSetting.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) : ∃ L : IntermediateField k E, ∀ x, x ∈ S.liftFieldAlgClosure ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1
  exact ⟨L, fun x => by rw [← hL]; rfl⟩

theorem StrictHenselianSetting.add_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL] at *; exact L.add_mem ha hb

theorem StrictHenselianSetting.mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL] at *; exact L.mul_mem ha hb

theorem StrictHenselianSetting.inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL] at *; exact L.inv_mem ha

theorem StrictHenselianSetting.one_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) : (1 : E) ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL]; exact L.one_mem

theorem StrictHenselianSetting.zero_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart (h1 : CoefficientFieldLifts S) : (0 : E) ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL]; exact L.zero_mem

theorem StrictHenselianSetting.ev_neg_one_of_isStdRg (hS : S.IsStandardRings) : S.residueEval (-1) = -1 := by
  simpa using hS.residueEval_algebraMap (-1)

theorem StrictHenselianSetting.ev_neg_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_mul (-1) (S.strictHenselization.neg_mem S.strictHenselization.one_mem) a ha
  rw [ev_neg_one_of_isStdRg hS] at h
  simpa using h

theorem StrictHenselianSetting.ev_sub_of_isStdRg' (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), ev_neg_of_isStdRg hS hb, ← sub_eq_add_neg]

theorem StrictHenselianSetting.ev_pow_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) (n : ℕ) : S.residueEval (a ^ n) = S.residueEval a ^ n := by
  induction n with
  | zero => simpa using ev_one_of_isStdRg' hS
  | succ n ih => rw [pow_succ, hS.residueEval_mul _ (S.strictHenselization.pow_mem ha n) _ ha, ih, pow_succ]

theorem StrictHenselianSetting.ev_inv_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp [ev_zero_of_isStdRg' hS]
  · have hi := inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 ha
    have h := hS.residueEval_mul a ha.1 a⁻¹ hi.1
    rw [mul_inv_cancel₀ h0, ev_one_of_isStdRg' hS] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem StrictHenselianSetting.up_add_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  have hab := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ha; have hB := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 hb
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hab.1 (add_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_add _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem StrictHenselianSetting.up_mul_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  have hab := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ha; have hB := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 hb
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hab.1 (mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_mul _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem StrictHenselianSetting.up_one_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.residueEvalInv 1 = 1 := by
  have h := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (algClosureInCompletion S.residueField).one_mem
  exact eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 h.1 (one_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1) (by rw [h.2, ev_one_of_isStdRg' hS])

theorem StrictHenselianSetting.up_zero_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.residueEvalInv 0 = 0 := by
  have h := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (algClosureInCompletion S.residueField).zero_mem
  exact eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 h.1 (zero_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1) (by rw [h.2, ev_zero_of_isStdRg' hS])

theorem StrictHenselianSetting.up_inv_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  have hi := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ((algClosureInCompletion S.residueField).inv_mem ha)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ha
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hi.1 (inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hA.1) ?_
  rw [hi.2, ev_inv_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS hA.1, hA.2]

theorem StrictHenselianSetting.up_pow_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℕ) :
    S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  induction n with
  | zero => simpa using up_one_of_coefficientFieldLifts_of_isStdRg h1 hS
  | succ n ih => rw [pow_succ, up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (pow_mem ha n) ha, ih, pow_succ]

theorem StrictHenselianSetting.up_zpow_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℤ) :
    S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using up_pow_of_coefficientFieldLifts_of_isStdRg h1 hS ha m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, up_inv_of_coefficientFieldLifts_of_isStdRg h1 hS (pow_mem ha _), up_pow_of_coefficientFieldLifts_of_isStdRg h1 hS ha m]

theorem StrictHenselianSetting.up_ne_zero_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro e
  have := (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ha).2
  rw [e, ev_zero_of_isStdRg' hS] at this
  exact h0 this.symm

theorem StrictHenselianSetting.xpow_zero_of_isStdRg (hS : S.IsStandardRings) : S.frame.valuePow 0 = 1 := by
  have hF := hS.frame_standard.2
  have h0 : (0 : ℝ) ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).zero_mem
  have e := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at e
  have hne := hF.valuePow_ne_zero 0 h0
  have : S.frame.valuePow 0 * (S.frame.valuePow 0 - 1) = 0 := by rw [mul_sub, ← e]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · exact sub_eq_zero.1 h

theorem StrictHenselianSetting.X_add_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b := by
  have hF := hS.frame_standard.2
  unfold liftedMonomial
  rw [hF.valuePow_add a ha b hb, up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (hF.valuePow_mem a ha) (hF.valuePow_mem b hb)]

theorem StrictHenselianSetting.X_zero_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial; rw [xpow_zero_of_isStdRg hS, up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]

theorem StrictHenselianSetting.X_ne_zero_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial a ≠ 0 :=
  up_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS (hS.frame_standard.2.valuePow_mem a ha) (hS.frame_standard.2.valuePow_ne_zero a ha)

theorem StrictHenselianSetting.X_neg_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-a) = (S.liftedMonomial a)⁻¹ := by
  have e := X_add_of_coefficientFieldLifts_of_isStdRg h1 hS ((divisibleValueGroup S.residueField).neg_mem ha) ha
  rw [neg_add_cancel, X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem StrictHenselianSetting.X_sub_eq_div_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a - b) = S.liftedMonomial a / S.liftedMonomial b := by
  rw [sub_eq_add_neg, X_add_of_coefficientFieldLifts_of_isStdRg h1 hS ha ((divisibleValueGroup S.residueField).neg_mem hb), X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hb, div_eq_mul_inv]

theorem StrictHenselianSetting.X_zsmul_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (n : ℤ) :
    S.liftedMonomial (n • a) = S.liftedMonomial a ^ n := by
  have hn : ∀ m : ℕ, S.liftedMonomial ((m : ℤ) • a) = S.liftedMonomial a ^ (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℤ) • a = (m : ℤ) • a + a := by push_cast; rw [add_smul, one_smul]
      rw [e, X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (zsmul_mem ha _) ha, ih]
      rw [zpow_natCast, zpow_natCast, pow_succ]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hn m
  · rw [neg_smul, X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS (zsmul_mem ha _), hn m, zpow_neg]

theorem StrictHenselianSetting.X_nsmul_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (n : ℕ) :
    S.liftedMonomial (n • a) = S.liftedMonomial a ^ n := by
  have := X_zsmul_of_coefficientFieldLifts_of_isStdRg h1 hS ha n
  simpa using this

theorem StrictHenselianSetting.X_sum_eq_prod_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (∑ i ∈ s, f i) = ∏ i ∈ s, S.liftedMonomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (hf i) (Submodule.sum_mem _ (fun j _ => hf j)), ih]

theorem StrictHenselianSetting.exists_X_eq_prod_chartMonomialCoord_zpow_of_mem_lattice_of_coefficientFieldLifts_of_isStdRg (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : ∃ b : Fin S.frame.valueRank → ℤ, S.liftedMonomial γ = ∏ i, S.chartMonomialCoord c i ^ b i := by
  have hg : ∀ i, c.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem
  obtain ⟨b, hb⟩ := (AddSubgroup.mem_closure_range_iff).1 hγ
  refine ⟨fun i => b i, ?_⟩
  rw [hb, Finsupp.sum_fintype b (fun i n => n • c.exponent i) (fun i => zero_smul ℤ _)]
  rw [X_sum_eq_prod_of_coefficientFieldLifts_of_isStdRg h1 hS _ _ (fun i => zsmul_mem (hg i) _)]
  exact Finset.prod_congr rfl (fun i _ => X_zsmul_of_coefficientFieldLifts_of_isStdRg h1 hS (hg i) _)

end

end Foliation.Curves.LocalToGlobal
