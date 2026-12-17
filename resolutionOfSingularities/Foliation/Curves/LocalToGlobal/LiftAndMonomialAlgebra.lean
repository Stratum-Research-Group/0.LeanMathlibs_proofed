import Foliation.Curves.LocalToGlobal.SettingBasicFacts
import Foliation.Curves.Local.Derivations.LocalDerivationStatements

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem generators_subset_henselizationIn (O : Subalgebra k E) (P C : Set E) : C ⊆ henselizationIn O P C := by
  intro x hx
  rw [henselizationIn, SetLike.mem_coe, Algebra.mem_sInf]
  intro H hH
  exact hH.2.1 hx

section

variable {S : StrictHenselianSetting k Ω E}

theorem up_mem_liftFieldAlgClosure_and_ev_up (h1 : CoefficientFieldLifts S) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := h1.2.2.2.2.2.1 a ha
  have : S.residueEvalInv a = hex.choose := by
    unfold residueEvalInv
    exact dif_pos hex
  rw [this]
  exact hex.choose_spec

theorem eq_of_mem_liftFieldAlgClosure_of_ev_eq (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem up_ev_of_mem_liftFieldAlgClosure' (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval h) = h := by
  have := up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.residueEval_mem h hh.1)
  exact eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 this.1 hh this.2

theorem exists_intermediateField_eq_liftFieldAlgClosure (h1 : CoefficientFieldLifts S) : ∃ L : IntermediateField k E, ∀ x, x ∈ S.liftFieldAlgClosure ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1
  exact ⟨L, fun x => by rw [← hL]; rfl⟩

theorem add_mem_liftFieldAlgClosure'' (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure h1
  rw [hL] at *; exact L.add_mem ha hb

theorem mul_mem_liftFieldAlgClosure'' (h1 : CoefficientFieldLifts S) {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure h1
  rw [hL] at *; exact L.mul_mem ha hb

theorem inv_mem_liftFieldAlgClosure''' (h1 : CoefficientFieldLifts S) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure h1
  rw [hL] at *; exact L.inv_mem ha

theorem one_mem_liftFieldAlgClosure'' (h1 : CoefficientFieldLifts S) : (1 : E) ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure h1
  rw [hL]; exact L.one_mem

theorem zero_mem_liftFieldAlgClosure'' (h1 : CoefficientFieldLifts S) : (0 : E) ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure h1
  rw [hL]; exact L.zero_mem

theorem LiftAlgebra.ev_neg_one (hS : S.IsStandard) : S.residueEval (-1) = -1 := by
  simpa using hS.residueEval_algebraMap (-1)

theorem LiftAlgebra.ev_neg (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_mul (-1) (S.strictHenselization.neg_mem S.strictHenselization.one_mem) a ha
  rw [ev_neg_one hS] at h
  simpa using h

theorem LiftAlgebra.ev_sub (hS : S.IsStandard) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), LiftAlgebra.ev_neg hS hb, ← sub_eq_add_neg]

theorem LiftAlgebra.ev_pow (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) (n : ℕ) : S.residueEval (a ^ n) = S.residueEval a ^ n := by
  induction n with
  | zero => simpa using ev_one_of_isStandard hS
  | succ n ih => rw [pow_succ, hS.residueEval_mul _ (S.strictHenselization.pow_mem ha n) _ ha, ih, pow_succ]

theorem ev_inv_of_mem_liftFieldAlgClosure' (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp [ev_zero_of_isStandard hS]
  · have hi := inv_mem_liftFieldAlgClosure''' h1 ha
    have h := hS.residueEval_mul a ha.1 a⁻¹ hi.1
    rw [mul_inv_cancel₀ h0, ev_one_of_isStandard hS] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem LiftAlgebra.up_add (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  have hab := up_mem_liftFieldAlgClosure_and_ev_up h1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up h1 ha; have hB := up_mem_liftFieldAlgClosure_and_ev_up h1 hb
  refine eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 hab.1 (add_mem_liftFieldAlgClosure'' h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_add _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem LiftAlgebra.up_mul (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  have hab := up_mem_liftFieldAlgClosure_and_ev_up h1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up h1 ha; have hB := up_mem_liftFieldAlgClosure_and_ev_up h1 hb
  refine eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 hab.1 (mul_mem_liftFieldAlgClosure'' h1 hA.1 hB.1) ?_
  rw [hab.2, hS.residueEval_mul _ hA.1.1 _ hB.1.1, hA.2, hB.2]

theorem LiftAlgebra.up_one (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) : S.residueEvalInv 1 = 1 := by
  have h := up_mem_liftFieldAlgClosure_and_ev_up h1 (algClosureInCompletion S.residueField).one_mem
  exact eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 h.1 (one_mem_liftFieldAlgClosure'' h1) (by rw [h.2, ev_one_of_isStandard hS])

theorem LiftAlgebra.up_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) : S.residueEvalInv 0 = 0 := by
  have h := up_mem_liftFieldAlgClosure_and_ev_up h1 (algClosureInCompletion S.residueField).zero_mem
  exact eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 h.1 (zero_mem_liftFieldAlgClosure'' h1) (by rw [h.2, ev_zero_of_isStandard hS])

theorem LiftAlgebra.up_inv (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  have hi := up_mem_liftFieldAlgClosure_and_ev_up h1 ((algClosureInCompletion S.residueField).inv_mem ha)
  have hA := up_mem_liftFieldAlgClosure_and_ev_up h1 ha
  refine eq_of_mem_liftFieldAlgClosure_of_ev_eq h1 hi.1 (inv_mem_liftFieldAlgClosure''' h1 hA.1) ?_
  rw [hi.2, ev_inv_of_mem_liftFieldAlgClosure' h1 hS hA.1, hA.2]

theorem LiftAlgebra.up_pow (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℕ) :
    S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  induction n with
  | zero => simpa using LiftAlgebra.up_one h1 hS
  | succ n ih => rw [pow_succ, LiftAlgebra.up_mul h1 hS (pow_mem ha n) ha, ih, pow_succ]

theorem LiftAlgebra.up_zpow (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (n : ℤ) :
    S.residueEvalInv (a ^ n) = S.residueEvalInv a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using LiftAlgebra.up_pow h1 hS ha m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, LiftAlgebra.up_inv h1 hS (pow_mem ha _), LiftAlgebra.up_pow h1 hS ha m]

theorem LiftAlgebra.up_ne_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro e
  have := (up_mem_liftFieldAlgClosure_and_ev_up h1 ha).2
  rw [e, ev_zero_of_isStandard hS] at this
  exact h0 this.symm

theorem LiftAlgebra.xpow_zero (hS : S.IsStandard) : S.frame.valuePow 0 = 1 := by
  have hF := hS.frame_standard.2
  have h0 : (0 : ℝ) ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).zero_mem
  have e := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at e
  have hne := hF.valuePow_ne_zero 0 h0
  have : S.frame.valuePow 0 * (S.frame.valuePow 0 - 1) = 0 := by rw [mul_sub, ← e]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · exact sub_eq_zero.1 h

theorem LiftAlgebra.X_add (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b := by
  have hF := hS.frame_standard.2
  unfold liftedMonomial
  rw [hF.valuePow_add a ha b hb, LiftAlgebra.up_mul h1 hS (hF.valuePow_mem a ha) (hF.valuePow_mem b hb)]

theorem LiftAlgebra.X_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial; rw [LiftAlgebra.xpow_zero hS, LiftAlgebra.up_one h1 hS]

theorem LiftAlgebra.X_ne_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial a ≠ 0 :=
  LiftAlgebra.up_ne_zero h1 hS (hS.frame_standard.2.valuePow_mem a ha) (hS.frame_standard.2.valuePow_ne_zero a ha)

theorem LiftAlgebra.X_neg (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-a) = (S.liftedMonomial a)⁻¹ := by
  have e := LiftAlgebra.X_add h1 hS ((divisibleValueGroup S.residueField).neg_mem ha) ha
  rw [neg_add_cancel, LiftAlgebra.X_zero h1 hS] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem LiftAlgebra.X_sub (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a - b) = S.liftedMonomial a / S.liftedMonomial b := by
  rw [sub_eq_add_neg, LiftAlgebra.X_add h1 hS ha ((divisibleValueGroup S.residueField).neg_mem hb), LiftAlgebra.X_neg h1 hS hb, div_eq_mul_inv]

theorem LiftAlgebra.X_zsmul (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (n : ℤ) :
    S.liftedMonomial (n • a) = S.liftedMonomial a ^ n := by
  have hn : ∀ m : ℕ, S.liftedMonomial ((m : ℤ) • a) = S.liftedMonomial a ^ (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [LiftAlgebra.X_zero h1 hS]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℤ) • a = (m : ℤ) • a + a := by push_cast; rw [add_smul, one_smul]
      rw [e, LiftAlgebra.X_add h1 hS (zsmul_mem ha _) ha, ih]
      rw [zpow_natCast, zpow_natCast, pow_succ]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hn m
  · rw [neg_smul, LiftAlgebra.X_neg h1 hS (zsmul_mem ha _), hn m, zpow_neg]

theorem LiftAlgebra.X_nsmul (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (n : ℕ) :
    S.liftedMonomial (n • a) = S.liftedMonomial a ^ n := by
  have := LiftAlgebra.X_zsmul h1 hS ha n
  simpa using this

theorem LiftAlgebra.X_sum (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (∑ i ∈ s, f i) = ∏ i ∈ s, S.liftedMonomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LiftAlgebra.X_zero h1 hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      LiftAlgebra.X_add h1 hS (hf i) (Submodule.sum_mem _ (fun j _ => hf j)), ih]

theorem exists_X_eq_prod_chartMonomialCoord_zpow (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : ∃ b : Fin S.frame.valueRank → ℤ, S.liftedMonomial γ = ∏ i, S.chartMonomialCoord c i ^ b i := by
  have hg : ∀ i, c.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem
  obtain ⟨b, hb⟩ := (AddSubgroup.mem_closure_range_iff).1 hγ
  refine ⟨fun i => b i, ?_⟩
  rw [hb, Finsupp.sum_fintype b (fun i n => n • c.exponent i) (fun i => zero_smul ℤ _)]
  rw [LiftAlgebra.X_sum h1 hS _ _ (fun i => zsmul_mem (hg i) _)]
  exact Finset.prod_congr rfl (fun i _ => LiftAlgebra.X_zsmul h1 hS (hg i) _)

end

end Foliation.Curves.LocalToGlobal
