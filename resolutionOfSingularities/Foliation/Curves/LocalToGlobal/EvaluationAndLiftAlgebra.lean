import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.LocalToGlobal.DerivationBasisStatement
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.Curves.Local.Derivations.LocalDerivationStatements

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem ev_zero (hS : S.IsStandard) : S.residueEval 0 = 0 := by
  have := hS.residueEval_algebraMap 0
  simpa using this

theorem ev_one (hS : S.IsStandard) : S.residueEval 1 = 1 := by
  have := hS.residueEval_algebraMap 1
  simpa using this

theorem ev_neg (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_add a ha (-a) (S.strictHenselization.neg_mem ha)
  rw [add_neg_cancel, ev_zero hS] at h
  linear_combination -h

theorem ev_sub (hS : S.IsStandard) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), ev_neg hS hb, sub_eq_add_neg]

theorem ev_sum (hS : S.IsStandard) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ev_zero hS
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hS.residueEval_add _ (hf a (Finset.mem_insert_self a s)) _
        (S.strictHenselization.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

section FTa

variable (h1 : CoefficientFieldLifts S)
include h1

theorem exists_intermediateField_coe_eq_liftFieldAlgClosure : ∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure := h1.2.2.2.1

theorem exists_intermediateField_mem_iff_mem_liftFieldAlgClosure : ∃ L : IntermediateField k E, ∀ x, x ∈ S.liftFieldAlgClosure ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := exists_intermediateField_coe_eq_liftFieldAlgClosure h1
  exact ⟨L, fun x => by rw [← hL]; rfl⟩

theorem add_mem_liftFieldAlgClosure' {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact L.add_mem ha hb

theorem mul_mem_liftFieldAlgClosure' {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact L.mul_mem ha hb

theorem neg_mem_liftFieldAlgClosure' {a : E} (ha : a ∈ S.liftFieldAlgClosure) : -a ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact L.neg_mem ha

theorem sub_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a - b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact L.sub_mem ha hb

theorem inv_mem_liftFieldAlgClosure'' {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact L.inv_mem ha

theorem algebraMap_mem_liftFieldAlgClosure' (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL]; exact L.algebraMap_mem c

theorem one_mem_liftFieldAlgClosure' : (1 : E) ∈ S.liftFieldAlgClosure := by simpa using algebraMap_mem_liftFieldAlgClosure' h1 1

theorem zero_mem_liftFieldAlgClosure' : (0 : E) ∈ S.liftFieldAlgClosure := by simpa using algebraMap_mem_liftFieldAlgClosure' h1 0

theorem sum_mem_liftFieldAlgClosure {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.liftFieldAlgClosure) :
    ∑ i ∈ s, f i ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_coe_eq_liftFieldAlgClosure h1
  have : ∀ i ∈ s, f i ∈ L := fun i hi => by rw [← SetLike.mem_coe, hL]; exact hf i hi
  rw [← hL]; exact L.sum_mem this

theorem prod_mem_liftFieldAlgClosure {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.liftFieldAlgClosure) :
    ∏ i ∈ s, f i ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_coe_eq_liftFieldAlgClosure h1
  have : ∀ i ∈ s, f i ∈ L := fun i hi => by rw [← SetLike.mem_coe, hL]; exact hf i hi
  rw [← hL]; exact L.prod_mem this

theorem zpow_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) (n : ℤ) : a ^ n ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure h1; rw [hL] at *; exact zpow_mem ha n

theorem eq_of_ev_eq_of_mem_liftFieldAlgClosure' {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem up_spec {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := h1.2.2.2.2.2.1 a ha
  rw [StrictHenselianSetting.residueEvalInv, dif_pos hex]
  exact hex.choose_spec

theorem up_mem_liftFieldAlgClosure {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure := (up_spec h1 ha).1

theorem ev_up {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEval (S.residueEvalInv a) = a := (up_spec h1 ha).2

variable (hS : S.IsStandard)
include hS

theorem ev_mem_Ka_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a ha.1

theorem up_ev {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval a) = a :=
  eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 (ev_mem_Ka_of_mem_liftFieldAlgClosure h1 hS ha)) ha (ev_up h1 (ev_mem_Ka_of_mem_liftFieldAlgClosure h1 hS ha))

theorem up_mul {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ((algClosureInCompletion S.residueField).mul_mem ha hb)) (mul_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ha) (up_mem_liftFieldAlgClosure h1 hb)) ?_
  rw [ev_up h1 ((algClosureInCompletion S.residueField).mul_mem ha hb), hS.residueEval_mul _ (up_mem_liftFieldAlgClosure h1 ha).1 _ (up_mem_liftFieldAlgClosure h1 hb).1, ev_up h1 ha,
    ev_up h1 hb]

theorem up_add {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ((algClosureInCompletion S.residueField).add_mem ha hb)) (add_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ha) (up_mem_liftFieldAlgClosure h1 hb)) ?_
  rw [ev_up h1 ((algClosureInCompletion S.residueField).add_mem ha hb), hS.residueEval_add _ (up_mem_liftFieldAlgClosure h1 ha).1 _ (up_mem_liftFieldAlgClosure h1 hb).1, ev_up h1 ha,
    ev_up h1 hb]

theorem up_neg {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (-a) = -S.residueEvalInv a := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ((algClosureInCompletion S.residueField).neg_mem ha)) (neg_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ha)) ?_
  rw [ev_up h1 ((algClosureInCompletion S.residueField).neg_mem ha), ev_neg hS (up_mem_liftFieldAlgClosure h1 ha).1, ev_up h1 ha]

theorem up_sub {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  rw [sub_eq_add_neg, up_add h1 hS ha ((algClosureInCompletion S.residueField).neg_mem hb), up_neg h1 hS hb, sub_eq_add_neg]

theorem up_one : S.residueEvalInv 1 = 1 := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 (algClosureInCompletion S.residueField).one_mem) (one_mem_liftFieldAlgClosure' h1) ?_
  rw [ev_up h1 (algClosureInCompletion S.residueField).one_mem, ev_one hS]

theorem up_zero : S.residueEvalInv 0 = 0 := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 (algClosureInCompletion S.residueField).zero_mem) (zero_mem_liftFieldAlgClosure' h1) ?_
  rw [ev_up h1 (algClosureInCompletion S.residueField).zero_mem, ev_zero hS]

theorem up_ne_zero {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro h; apply h0; rw [← ev_up h1 ha, h, ev_zero hS]

theorem ev_inv_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp [ev_zero hS]
  · have h := hS.residueEval_mul a ha.1 a⁻¹ (inv_mem_liftFieldAlgClosure'' h1 ha).1
    rw [mul_inv_cancel₀ h0, ev_one hS] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem up_inv {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ((algClosureInCompletion S.residueField).inv_mem ha)) (inv_mem_liftFieldAlgClosure'' h1 (up_mem_liftFieldAlgClosure h1 ha)) ?_
  rw [ev_up h1 ((algClosureInCompletion S.residueField).inv_mem ha), ev_inv_of_mem_liftFieldAlgClosure h1 hS (up_mem_liftFieldAlgClosure h1 ha), ev_up h1 ha]

theorem up_algebraMap (c : k) : S.residueEvalInv (algebraMap k Ω c) = algebraMap k E c := by
  refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' h1 (up_mem_liftFieldAlgClosure h1 ((algClosureInCompletion S.residueField).algebraMap_mem c)) (algebraMap_mem_liftFieldAlgClosure' h1 c) ?_
  rw [ev_up h1 ((algClosureInCompletion S.residueField).algebraMap_mem c), hS.residueEval_algebraMap]

end FTa

section X

variable (hS : S.IsStandard)
include hS

theorem Fr_isMonomialFrame : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem xpow_mem_Ka {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := (Fr_isMonomialFrame hS).valuePow_mem γ hγ

theorem xpow_ne_zero {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow γ ≠ 0 := (Fr_isMonomialFrame hS).valuePow_ne_zero γ hγ

theorem xpow_add {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) :
    S.frame.valuePow (γ + δ) = S.frame.valuePow γ * S.frame.valuePow δ := (Fr_isMonomialFrame hS).valuePow_add γ hγ δ hδ

theorem xpow_zero : S.frame.valuePow 0 = 1 := by
  have h := xpow_add hS (divisibleValueGroup S.residueField).zero_mem (divisibleValueGroup S.residueField).zero_mem
  rw [add_zero] at h
  have hne := xpow_ne_zero hS (divisibleValueGroup S.residueField).zero_mem
  exact (mul_eq_left₀ hne).1 h.symm

theorem xpow_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow (-γ) = (S.frame.valuePow γ)⁻¹ := by
  have h := xpow_add hS hγ ((divisibleValueGroup S.residueField).neg_mem hγ)
  rw [add_neg_cancel, xpow_zero hS] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem xpow_sub {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) :
    S.frame.valuePow (γ - δ) = S.frame.valuePow γ * (S.frame.valuePow δ)⁻¹ := by
  rw [sub_eq_add_neg, xpow_add hS hγ ((divisibleValueGroup S.residueField).neg_mem hδ), xpow_neg hS hδ]

theorem addValReal_xpow {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : addValReal (S.frame.valuePow γ) = γ := (Fr_isMonomialFrame hS).addValReal_valuePow γ hγ

theorem norm_xpow {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : ‖S.frame.valuePow γ‖ = Real.exp (-γ) := by
  have h := addValReal_xpow hS hγ
  have hpos : 0 < ‖S.frame.valuePow γ‖ := norm_pos_iff.2 (xpow_ne_zero hS hγ)
  unfold addValReal at h
  have : -γ = Real.log ‖S.frame.valuePow γ‖ := by linarith
  rw [this, Real.exp_log hpos]

theorem norm_xpow_lt_one {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (h0 : 0 < γ) : ‖S.frame.valuePow γ‖ < 1 := by
  rw [norm_xpow hS hγ]; exact Real.exp_lt_one_iff.2 (by linarith)

theorem norm_xpow_le_one {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (h0 : 0 ≤ γ) : ‖S.frame.valuePow γ‖ ≤ 1 := by
  rw [norm_xpow hS hγ]; exact Real.exp_le_one_iff.2 (by linarith)

variable (h1 : CoefficientFieldLifts S)
include h1

theorem X_mem_liftFieldAlgClosure {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ∈ S.liftFieldAlgClosure := up_mem_liftFieldAlgClosure h1 (xpow_mem_Ka hS hγ)

theorem ev_X {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ := ev_up h1 (xpow_mem_Ka hS hγ)

theorem X_add {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ + δ) = S.liftedMonomial γ * S.liftedMonomial δ := by
  unfold StrictHenselianSetting.liftedMonomial; rw [xpow_add hS hγ hδ, up_mul h1 hS (xpow_mem_Ka hS hγ) (xpow_mem_Ka hS hδ)]

theorem X_zero : S.liftedMonomial 0 = 1 := by unfold StrictHenselianSetting.liftedMonomial; rw [xpow_zero hS, up_one h1 hS]

theorem X_ne_zero {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 :=
  up_ne_zero h1 hS (xpow_mem_Ka hS hγ) (xpow_ne_zero hS hγ)

theorem X_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ := by
  unfold StrictHenselianSetting.liftedMonomial; rw [xpow_neg hS hγ, up_inv h1 hS (xpow_mem_Ka hS hγ)]

theorem X_sub {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ - δ) = S.liftedMonomial γ * (S.liftedMonomial δ)⁻¹ := by
  rw [sub_eq_add_neg, X_add hS h1 hγ ((divisibleValueGroup S.residueField).neg_mem hδ), X_neg hS h1 hδ]

theorem X_mul_X_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ * S.liftedMonomial (-γ) = 1 := by
  rw [X_neg hS h1 hγ, mul_inv_cancel₀ (X_ne_zero hS h1 hγ)]

theorem X_zsmul {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℤ) : S.liftedMonomial (n • γ) = S.liftedMonomial γ ^ n := by
  have hm : ∀ m : ℤ, m • γ ∈ divisibleValueGroup S.residueField := fun m => (divisibleValueGroup S.residueField).toAddSubgroup.zsmul_mem hγ m
  induction n using Int.induction_on with
  | zero => simp [X_zero hS h1]
  | succ n ih =>
    rw [add_zsmul, one_zsmul, X_add hS h1 (hm n) hγ, ih, zpow_add_one₀ (X_ne_zero hS h1 hγ)]
  | pred n ih =>
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg, X_add hS h1 (hm _) ((divisibleValueGroup S.residueField).neg_mem hγ), ih,
      X_neg hS h1 hγ, ← zpow_neg_one, ← zpow_add₀ (X_ne_zero hS h1 hγ)]

end X

theorem natCast_mul_mem_divisibleValueGroup' {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℕ) : (n : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
  rw [← nsmul_eq_mul]; exact (divisibleValueGroup S.residueField).toAddSubmonoid.nsmul_mem hγ n

theorem intCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℤ) : (n : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
  rw [← zsmul_eq_mul]; exact (divisibleValueGroup S.residueField).toAddSubgroup.zsmul_mem hγ n

theorem abs_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : |γ| ∈ divisibleValueGroup S.residueField := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact (divisibleValueGroup S.residueField).neg_mem hγ

theorem Mv_mem_divisibleValueGroup {s0 M : ℝ} (hs : s0 ∈ divisibleValueGroup S.residueField) (hM : M ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := by
  unfold StrictHenselianSetting.scaleExponent
  split_ifs
  · have := (divisibleValueGroup S.residueField).add_mem hM hM; rwa [← two_mul] at this
  · exact (divisibleValueGroup S.residueField).add_mem hM (natCast_mul_mem_divisibleValueGroup' hs _)

theorem natCast_mul_mem_addSubgroup {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) (n : ℕ) : (n : ℝ) * γ ∈ L := by
  rw [← nsmul_eq_mul]; exact L.nsmul_mem hγ n

theorem intCast_mul_mem_addSubgroup {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) (n : ℤ) : (n : ℝ) * γ ∈ L := by
  rw [← zsmul_eq_mul]; exact L.zsmul_mem hγ n

theorem abs_mem_addSubgroup {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) : |γ| ∈ L := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact L.neg_mem hγ

theorem Mv_mem_addSubgroup {L : AddSubgroup ℝ} {s0 M : ℝ} (hs : s0 ∈ L) (hM : M ∈ L) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ L := by
  unfold StrictHenselianSetting.scaleExponent
  split_ifs
  · have := natCast_mul_mem_addSubgroup hM 2; push_cast at this; exact this
  · exact L.add_mem hM (natCast_mul_mem_addSubgroup hs _)

theorem subset_henselizationIn' (Osh : Subalgebra k E) (P C : Set E) : C ⊆ henselizationIn Osh P C := fun _ hx =>
  Algebra.mem_sInf.2 fun _ hH => hH.2.1 hx

theorem chartRing_subset_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartRing c ⊆ S.chartScaledHenselization c M := fun _ hx =>
  subset_henselizationIn' _ _ _ (Or.inl hx)

theorem omega_mem_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.chartScaledHenselization c M :=
  subset_henselizationIn' _ _ _ (Or.inr ⟨i, rfl⟩)

theorem omega_mem_valuationRingScaledHenselization (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.valuationRingScaledHenselization M :=
  subset_henselizationIn' _ _ _ (Or.inr ⟨i, rfl⟩)

theorem Oc_le_Osh : S.valuationRingPreimage ≤ S.strictHenselization := Algebra.adjoin_le fun _ h => h.1

section Chart

variable (hS : S.IsStandard)
include hS

theorem isTower_T' : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem L_J_eq_Ka : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

variable (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
include hL7 hc

theorem mem_R_J_of_mem_R {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : a ∈ c.stageRing S.extendedTower.numBlocks :=
  TowerChart.R_monotone c hj ha

theorem mem_Ka_and_norm_le_one_of_mem_R_J {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField ∧ ‖a‖ ≤ 1 := by
  have h := ((hL7 S.extendedTower (isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
  refine ⟨?_, h.2⟩
  have := h.1
  rwa [L_J_eq_Ka hS] at this

theorem mem_Ka_of_mem_R {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : a ∈ algClosureInCompletion S.residueField :=
  (mem_Ka_and_norm_le_one_of_mem_R_J hS hL7 hc (mem_R_J_of_mem_R hS hL7 hc hj ha)).1

theorem isDominatedHenselianSubring_R_J : IsDominatedHenselianSubring (c.stageRing S.extendedTower.numBlocks) := ((hL7 S.extendedTower (isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl).2.1

theorem isIntegrallyClosed_R_J : IsIntegrallyClosed (c.stageRing S.extendedTower.numBlocks) :=
  ((hL7 S.extendedTower (isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl).2.2.2.2.2.2.1

variable (h1 : CoefficientFieldLifts S)
include h1

theorem up_mem_chartRing {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : S.residueEvalInv a ∈ S.chartRing c :=
  ⟨up_mem_liftFieldAlgClosure h1 (mem_Ka_of_mem_R hS hL7 hc hj ha), by
    rw [ev_up h1 (mem_Ka_of_mem_R hS hL7 hc hj ha)]; exact mem_R_J_of_mem_R hS hL7 hc hj ha⟩

theorem up_mem_R {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) (M : Fin S.dim → ℝ) :
    S.residueEvalInv a ∈ S.chartScaledHenselization c M :=
  chartRing_subset_R c M (up_mem_chartRing hS hL7 hc h1 hj ha)

theorem X_mem_R {N : ℝ} (hN : S.frame.valuePow N ∈ c.stageRing 0) (M : Fin S.dim → ℝ) : S.liftedMonomial N ∈ S.chartScaledHenselization c M :=
  up_mem_R hS hL7 hc h1 (Nat.zero_le _) hN M

theorem chartMonomialCoord_mem_R (i : Fin S.frame.valueRank) (M : Fin S.dim → ℝ) : S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := by
  have hb := hc.isBaseChart
  have : S.frame.valuePow (c.exponent i) ∈ c.stageRing 0 := by
    show c.toBaseChart.monomial i ∈ c.toBaseChart.baseRing
    exact Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  exact X_mem_R hS hL7 hc h1 this M

end Chart

section RFacts

variable (hS : S.IsStandard) (h2 : ValuationRingPreimageHenselian S) (h5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
  {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
include h2 h5 hc hM

theorem R_le_valuationRingScaledHenselization : S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M := (h5 c hc M hM).1

theorem R_le_Osh : S.chartScaledHenselization c M ≤ S.strictHenselization :=
  (R_le_valuationRingScaledHenselization h2 h5 hc hM).trans (((h2.2.2.2.2.2.2 M fun i => (hM i).1).2.1.1).trans Oc_le_Osh)

theorem isHenselianLocalAt_R : IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet := (h5 c hc M hM).2.1.2.1

theorem ev_omega_eq_zero (i : Fin S.dim) : S.residueEval (S.scaledParam M i) = 0 := by
  have h := (h2.2.2.2.2.2.2 M fun i => (hM i).1).2.2.2.1 ⟨S.scaledParam M i, omega_mem_valuationRingScaledHenselization M i⟩
  refine h.1 (Ideal.subset_span ⟨i, rfl⟩)

end RFacts

section Lam

variable {R : Subalgebra k E} {bd : Set E}

theorem add_mem_logDerivations {V W : Derivation k E E} (hV : V ∈ logDerivations R bd) (hW : W ∈ logDerivations R bd) :
    V + W ∈ logDerivations R bd := by
  refine ⟨fun s hs => R.add_mem (hV.1 s hs) (hW.1 s hs), fun x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := hV.2 x hx
  obtain ⟨g', hg', hgx'⟩ := hW.2 x hx
  exact ⟨g + g', R.add_mem hg hg', by simp [hgx, hgx', mul_add]⟩

theorem zero_mem_logDerivations : (0 : Derivation k E E) ∈ logDerivations R bd :=
  ⟨fun _ _ => by simpa using R.zero_mem, fun x _ => ⟨0, R.zero_mem, by simp⟩⟩

theorem smul_mem_logDerivations {V : Derivation k E E} (hV : V ∈ logDerivations R bd) {g : E} (hg : g ∈ R) :
    g • V ∈ logDerivations R bd := by
  refine ⟨fun s hs => by simpa using R.mul_mem hg (hV.1 s hs), fun x hx => ?_⟩
  obtain ⟨h, hh, hhx⟩ := hV.2 x hx
  exact ⟨g * h, R.mul_mem hg hh, by simp [hhx]; ring⟩

theorem sum_mem_logDerivations {ι : Type*} (s : Finset ι) (V : ι → Derivation k E E) (hV : ∀ i ∈ s, V i ∈ logDerivations R bd) :
    ∑ i ∈ s, V i ∈ logDerivations R bd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero_mem_logDerivations
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_logDerivations (hV a (Finset.mem_insert_self a s)) (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

theorem sub_mem_logDerivations {V W : Derivation k E E} (hV : V ∈ logDerivations R bd) (hW : W ∈ logDerivations R bd) :
    V - W ∈ logDerivations R bd := by
  have : V - W = V + (-1 : E) • W := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this]
  exact add_mem_logDerivations hV (smul_mem_logDerivations hW (R.neg_mem R.one_mem))

end Lam

end Foliation.Curves.LocalToGlobal
