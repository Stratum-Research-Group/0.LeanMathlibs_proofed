import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.LocalToGlobal.DerivationBasisStatement
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_zero_of_isStdRg (hS : S.IsStandardRings) : S.residueEval 0 = 0 := by
  have := hS.residueEval_algebraMap 0
  simpa using this

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_one_of_isStdRg (hS : S.IsStandardRings) : S.residueEval 1 = 1 := by
  have := hS.residueEval_algebraMap 1
  simpa using this

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_neg_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a := by
  have h := hS.residueEval_add a ha (-a) (S.strictHenselization.neg_mem ha)
  rw [add_neg_cancel, CodimOne.CurvesInputs.ev_zero_of_isStdRg hS] at h
  linear_combination -h

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_sub_of_isStdRg (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  rw [sub_eq_add_neg, hS.residueEval_add a ha _ (S.strictHenselization.neg_mem hb), CodimOne.CurvesInputs.ev_neg_of_isStdRg hS hb, sub_eq_add_neg]

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_sum_of_isStdRg (hS : S.IsStandardRings) {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CodimOne.CurvesInputs.ev_zero_of_isStdRg hS
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hS.residueEval_add _ (hf a (Finset.mem_insert_self a s)) _
        (S.strictHenselization.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

section FTa

variable (h1 : CoefficientFieldLifts S)
include h1

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_intermediateField_coe_eq_liftFieldAlgClosure_of_coefficientFieldLifts : ∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure := h1.2.2.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts : ∃ L : IntermediateField k E, ∀ x, x ∈ S.liftFieldAlgClosure ↔ x ∈ L := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_coe_eq_liftFieldAlgClosure_of_coefficientFieldLifts h1
  exact ⟨L, fun x => by rw [← hL]; rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact L.add_mem ha hb

theorem _root_.Foliation.CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact L.mul_mem ha hb

theorem _root_.Foliation.CodimOne.CurvesInputs.neg_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a : E} (ha : a ∈ S.liftFieldAlgClosure) : -a ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact L.neg_mem ha

theorem _root_.Foliation.CodimOne.CurvesInputs.sub_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a - b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact L.sub_mem ha hb

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact L.inv_mem ha

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL]; exact L.algebraMap_mem c

theorem _root_.Foliation.CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure_of_coefficientFieldLifts : (1 : E) ∈ S.liftFieldAlgClosure := by simpa using CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 1

theorem _root_.Foliation.CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure_of_coefficientFieldLifts : (0 : E) ∈ S.liftFieldAlgClosure := by simpa using CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 0

theorem _root_.Foliation.CodimOne.CurvesInputs.sum_mem_liftFieldAlgClosure_of_coefficientFieldLifts {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.liftFieldAlgClosure) :
    ∑ i ∈ s, f i ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_coe_eq_liftFieldAlgClosure_of_coefficientFieldLifts h1
  have : ∀ i ∈ s, f i ∈ L := fun i hi => by rw [← SetLike.mem_coe, hL]; exact hf i hi
  rw [← hL]; exact L.sum_mem this

theorem _root_.Foliation.CodimOne.CurvesInputs.prod_mem_liftFieldAlgClosure_of_coefficientFieldLifts {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.liftFieldAlgClosure) :
    ∏ i ∈ s, f i ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_coe_eq_liftFieldAlgClosure_of_coefficientFieldLifts h1
  have : ∀ i ∈ s, f i ∈ L := fun i hi => by rw [← SetLike.mem_coe, hL]; exact hf i hi
  rw [← hL]; exact L.prod_mem this

theorem _root_.Foliation.CodimOne.CurvesInputs.zpow_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a : E} (ha : a ∈ S.liftFieldAlgClosure) (n : ℤ) : a ^ n ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1; rw [hL] at *; exact zpow_mem ha n

theorem _root_.Foliation.CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := h1.2.2.2.2.2.1 a ha
  rw [StrictHenselianSetting.residueEvalInv, dif_pos hex]
  exact hex.choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure := (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts h1 ha).1

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEval (S.residueEvalInv a) = a := (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts h1 ha).2

variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a ha.1

theorem _root_.Foliation.CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval a) = a :=
  CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS ha)) ha (CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS ha))

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).mul_mem ha hb)) (CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha) (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hb)) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).mul_mem ha hb), hS.residueEval_mul _ (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha).1 _ (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hb).1, CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha,
    CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 hb]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_add_of_coefficientFieldLifts_of_isStdRg {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).add_mem ha hb)) (CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha) (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hb)) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).add_mem ha hb), hS.residueEval_add _ (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha).1 _ (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 hb).1, CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha,
    CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 hb]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_neg_of_coefficientFieldLifts_of_isStdRg {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (-a) = -S.residueEvalInv a := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).neg_mem ha)) (CodimOne.CurvesInputs.neg_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha)) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).neg_mem ha), CodimOne.CurvesInputs.ev_neg_of_isStdRg hS (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha).1, CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_sub_of_coefficientFieldLifts_of_isStdRg {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  rw [sub_eq_add_neg, CodimOne.CurvesInputs.up_add_of_coefficientFieldLifts_of_isStdRg h1 hS ha ((algClosureInCompletion S.residueField).neg_mem hb), CodimOne.CurvesInputs.up_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hb, sub_eq_add_neg]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_one_of_coefficientFieldLifts_of_isStdRg : S.residueEvalInv 1 = 1 := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (algClosureInCompletion S.residueField).one_mem) (CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (algClosureInCompletion S.residueField).one_mem, CodimOne.CurvesInputs.ev_one_of_isStdRg hS]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_zero_of_coefficientFieldLifts_of_isStdRg : S.residueEvalInv 0 = 0 := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (algClosureInCompletion S.residueField).zero_mem) (CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (algClosureInCompletion S.residueField).zero_mem, CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_ne_zero_of_coefficientFieldLifts_of_isStdRg {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro h; apply h0; rw [← CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha, h, CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_inv_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp [CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]
  · have h := hS.residueEval_mul a ha.1 a⁻¹ (CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha).1
    rw [mul_inv_cancel₀ h0, CodimOne.CurvesInputs.ev_one_of_isStdRg hS] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem _root_.Foliation.CodimOne.CurvesInputs.up_inv_of_coefficientFieldLifts_of_isStdRg {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).inv_mem ha)) (CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha)) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).inv_mem ha), CodimOne.CurvesInputs.ev_inv_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ha), CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ha]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts_of_isStdRg (c : k) : S.residueEvalInv (algebraMap k Ω c) = algebraMap k E c := by
  refine CodimOne.CurvesInputs.eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).algebraMap_mem c)) (CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 c) ?_
  rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 ((algClosureInCompletion S.residueField).algebraMap_mem c), hS.residueEval_algebraMap]

end FTa

section X

variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := (CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg hS).valuePow_mem γ hγ

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_ne_zero_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow γ ≠ 0 := (CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg hS).valuePow_ne_zero γ hγ

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_add_of_isStdRg {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) :
    S.frame.valuePow (γ + δ) = S.frame.valuePow γ * S.frame.valuePow δ := (CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg hS).valuePow_add γ hγ δ hδ

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_zero_of_isStdRg : S.frame.valuePow 0 = 1 := by
  have h := CodimOne.CurvesInputs.xpow_add_of_isStdRg hS (divisibleValueGroup S.residueField).zero_mem (divisibleValueGroup S.residueField).zero_mem
  rw [add_zero] at h
  have hne := CodimOne.CurvesInputs.xpow_ne_zero_of_isStdRg hS (divisibleValueGroup S.residueField).zero_mem
  exact (mul_eq_left₀ hne).1 h.symm

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_neg_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.frame.valuePow (-γ) = (S.frame.valuePow γ)⁻¹ := by
  have h := CodimOne.CurvesInputs.xpow_add_of_isStdRg hS hγ ((divisibleValueGroup S.residueField).neg_mem hγ)
  rw [add_neg_cancel, CodimOne.CurvesInputs.xpow_zero_of_isStdRg hS] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem _root_.Foliation.CodimOne.CurvesInputs.xpow_sub_of_isStdRg {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) :
    S.frame.valuePow (γ - δ) = S.frame.valuePow γ * (S.frame.valuePow δ)⁻¹ := by
  rw [sub_eq_add_neg, CodimOne.CurvesInputs.xpow_add_of_isStdRg hS hγ ((divisibleValueGroup S.residueField).neg_mem hδ), CodimOne.CurvesInputs.xpow_neg_of_isStdRg hS hδ]

theorem _root_.Foliation.CodimOne.CurvesInputs.addValReal_xpow_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : addValReal (S.frame.valuePow γ) = γ := (CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg hS).addValReal_valuePow γ hγ

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_xpow_eq_exp_neg_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : ‖S.frame.valuePow γ‖ = Real.exp (-γ) := by
  have h := CodimOne.CurvesInputs.addValReal_xpow_of_isStdRg hS hγ
  have hpos : 0 < ‖S.frame.valuePow γ‖ := norm_pos_iff.2 (CodimOne.CurvesInputs.xpow_ne_zero_of_isStdRg hS hγ)
  unfold addValReal at h
  have : -γ = Real.log ‖S.frame.valuePow γ‖ := by linarith
  rw [this, Real.exp_log hpos]

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_xpow_lt_one_of_pos_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (h0 : 0 < γ) : ‖S.frame.valuePow γ‖ < 1 := by
  rw [CodimOne.CurvesInputs.norm_xpow_eq_exp_neg_of_isStdRg hS hγ]; exact Real.exp_lt_one_iff.2 (by linarith)

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_xpow_le_one_of_nonneg_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (h0 : 0 ≤ γ) : ‖S.frame.valuePow γ‖ ≤ 1 := by
  rw [CodimOne.CurvesInputs.norm_xpow_eq_exp_neg_of_isStdRg hS hγ]; exact Real.exp_le_one_iff.2 (by linarith)

variable (h1 : CoefficientFieldLifts S)
include h1

theorem _root_.Foliation.CodimOne.CurvesInputs.X_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ∈ S.liftFieldAlgClosure := CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hγ)

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_X_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ := CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hγ)

theorem _root_.Foliation.CodimOne.CurvesInputs.X_add_of_coefficientFieldLifts_of_isStdRg {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ + δ) = S.liftedMonomial γ * S.liftedMonomial δ := by
  unfold StrictHenselianSetting.liftedMonomial; rw [CodimOne.CurvesInputs.xpow_add_of_isStdRg hS hγ hδ, CodimOne.CurvesInputs.up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hγ) (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hδ)]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_zero_of_coefficientFieldLifts_of_isStdRg : S.liftedMonomial 0 = 1 := by unfold StrictHenselianSetting.liftedMonomial; rw [CodimOne.CurvesInputs.xpow_zero_of_isStdRg hS, CodimOne.CurvesInputs.up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 :=
  CodimOne.CurvesInputs.up_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hγ) (CodimOne.CurvesInputs.xpow_ne_zero_of_isStdRg hS hγ)

theorem _root_.Foliation.CodimOne.CurvesInputs.X_neg_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ := by
  unfold StrictHenselianSetting.liftedMonomial; rw [CodimOne.CurvesInputs.xpow_neg_of_isStdRg hS hγ, CodimOne.CurvesInputs.up_inv_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS hγ)]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_sub_of_coefficientFieldLifts_of_isStdRg {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ - δ) = S.liftedMonomial γ * (S.liftedMonomial δ)⁻¹ := by
  rw [sub_eq_add_neg, CodimOne.CurvesInputs.X_add_of_coefficientFieldLifts_of_isStdRg hS h1 hγ ((divisibleValueGroup S.residueField).neg_mem hδ), CodimOne.CurvesInputs.X_neg_of_coefficientFieldLifts_of_isStdRg hS h1 hδ]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_mul_X_neg_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ * S.liftedMonomial (-γ) = 1 := by
  rw [CodimOne.CurvesInputs.X_neg_of_coefficientFieldLifts_of_isStdRg hS h1 hγ, mul_inv_cancel₀ (CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg hS h1 hγ)]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_zsmul_of_coefficientFieldLifts_of_isStdRg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℤ) : S.liftedMonomial (n • γ) = S.liftedMonomial γ ^ n := by
  have hm : ∀ m : ℤ, m • γ ∈ divisibleValueGroup S.residueField := fun m => (divisibleValueGroup S.residueField).toAddSubgroup.zsmul_mem hγ m
  induction n using Int.induction_on with
  | zero => simp [CodimOne.CurvesInputs.X_zero_of_coefficientFieldLifts_of_isStdRg hS h1]
  | succ n ih =>
    rw [add_zsmul, one_zsmul, CodimOne.CurvesInputs.X_add_of_coefficientFieldLifts_of_isStdRg hS h1 (hm n) hγ, ih, zpow_add_one₀ (CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg hS h1 hγ)]
  | pred n ih =>
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg, CodimOne.CurvesInputs.X_add_of_coefficientFieldLifts_of_isStdRg hS h1 (hm _) ((divisibleValueGroup S.residueField).neg_mem hγ), ih,
      CodimOne.CurvesInputs.X_neg_of_coefficientFieldLifts_of_isStdRg hS h1 hγ, ← zpow_neg_one, ← zpow_add₀ (CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg hS h1 hγ)]

end X

theorem _root_.Foliation.CodimOne.CurvesInputs.natCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℕ) : (n : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
  rw [← nsmul_eq_mul]; exact (divisibleValueGroup S.residueField).toAddSubmonoid.nsmul_mem hγ n

theorem _root_.Foliation.CodimOne.CurvesInputs.intCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (n : ℤ) : (n : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
  rw [← zsmul_eq_mul]; exact (divisibleValueGroup S.residueField).toAddSubgroup.zsmul_mem hγ n

theorem _root_.Foliation.CodimOne.CurvesInputs.abs_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : |γ| ∈ divisibleValueGroup S.residueField := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact (divisibleValueGroup S.residueField).neg_mem hγ

theorem _root_.Foliation.CodimOne.CurvesInputs.Mv_mem_divisibleValueGroup {s0 M : ℝ} (hs : s0 ∈ divisibleValueGroup S.residueField) (hM : M ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := by
  unfold StrictHenselianSetting.scaleExponent
  split_ifs
  · have := (divisibleValueGroup S.residueField).add_mem hM hM; rwa [← two_mul] at this
  · exact (divisibleValueGroup S.residueField).add_mem hM (CodimOne.CurvesInputs.natCast_mul_mem_divisibleValueGroup hs _)

theorem _root_.Foliation.CodimOne.CurvesInputs.natCast_mul_mem_addSubgroup_real {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) (n : ℕ) : (n : ℝ) * γ ∈ L := by
  rw [← nsmul_eq_mul]; exact L.nsmul_mem hγ n

theorem _root_.Foliation.CodimOne.CurvesInputs.intCast_mul_mem_addSubgroup_real {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) (n : ℤ) : (n : ℝ) * γ ∈ L := by
  rw [← zsmul_eq_mul]; exact L.zsmul_mem hγ n

theorem _root_.Foliation.CodimOne.CurvesInputs.abs_mem_addSubgroup_real {L : AddSubgroup ℝ} {γ : ℝ} (hγ : γ ∈ L) : |γ| ∈ L := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact L.neg_mem hγ

theorem _root_.Foliation.CodimOne.CurvesInputs.Mv_mem_addSubgroup_real {L : AddSubgroup ℝ} {s0 M : ℝ} (hs : s0 ∈ L) (hM : M ∈ L) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ L := by
  unfold StrictHenselianSetting.scaleExponent
  split_ifs
  · have := CodimOne.CurvesInputs.natCast_mul_mem_addSubgroup_real hM 2; push_cast at this; exact this
  · exact L.add_mem hM (CodimOne.CurvesInputs.natCast_mul_mem_addSubgroup_real hs _)

theorem _root_.Foliation.CodimOne.CurvesInputs.subset_henselizationIn' (Osh : Subalgebra k E) (P C : Set E) : C ⊆ henselizationIn Osh P C := fun _ hx =>
  Algebra.mem_sInf.2 fun _ hH => hH.2.1 hx

theorem _root_.Foliation.CodimOne.CurvesInputs.chartRing_subset_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartRing c ⊆ S.chartScaledHenselization c M := fun _ hx =>
  CodimOne.CurvesInputs.subset_henselizationIn' _ _ _ (Or.inl hx)

theorem _root_.Foliation.CodimOne.CurvesInputs.omega_mem_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.chartScaledHenselization c M :=
  CodimOne.CurvesInputs.subset_henselizationIn' _ _ _ (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.omega_mem_valuationRingScaledHenselization (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.valuationRingScaledHenselization M :=
  CodimOne.CurvesInputs.subset_henselizationIn' _ _ _ (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.Oc_le_Osh : S.valuationRingPreimage ≤ S.strictHenselization := Algebra.adjoin_le fun _ h => h.1

section Chart

variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.isTower_T'_of_isStdRg : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.top_field_of_tower_eq_Ka_of_isStdRg : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

variable (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
include hL7 hc

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_chartRing_top_of_mem_of_le_of_isStdRg {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : a ∈ c.stageRing S.extendedTower.numBlocks :=
  TowerChart.R_monotone c hj ha

theorem _root_.Foliation.CodimOne.CurvesInputs.chartRing_top_subset_Ka_norm_le_one_of_isStdRg {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField ∧ ‖a‖ ≤ 1 := by
  have h := ((hL7 S.extendedTower (CodimOne.CurvesInputs.isTower_T'_of_isStdRg hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
  refine ⟨?_, h.2⟩
  have := h.1
  rwa [CodimOne.CurvesInputs.top_field_of_tower_eq_Ka_of_isStdRg hS] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.chartRing_subset_Ka_of_isStdRg {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : a ∈ algClosureInCompletion S.residueField :=
  (CodimOne.CurvesInputs.chartRing_top_subset_Ka_norm_le_one_of_isStdRg hS hL7 hc (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_of_le_of_isStdRg hS hL7 hc hj ha)).1

theorem _root_.Foliation.CodimOne.CurvesInputs.isDominatedHenselianSubring_chartRing_top_of_isStdRg : IsDominatedHenselianSubring (c.stageRing S.extendedTower.numBlocks) := ((hL7 S.extendedTower (CodimOne.CurvesInputs.isTower_T'_of_isStdRg hS) c hc).2 S.extendedTower.numBlocks le_rfl).2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.isIntegrallyClosed_chartRing_top_of_isStdRg : IsIntegrallyClosed (c.stageRing S.extendedTower.numBlocks) :=
  ((hL7 S.extendedTower (CodimOne.CurvesInputs.isTower_T'_of_isStdRg hS) c hc).2 S.extendedTower.numBlocks le_rfl).2.2.2.2.2.2.1

variable (h1 : CoefficientFieldLifts S)
include h1

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_chartRing_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : S.residueEvalInv a ∈ S.chartRing c :=
  ⟨CodimOne.CurvesInputs.up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.chartRing_subset_Ka_of_isStdRg hS hL7 hc hj ha), by
    rw [CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 (CodimOne.CurvesInputs.chartRing_subset_Ka_of_isStdRg hS hL7 hc hj ha)]; exact CodimOne.CurvesInputs.mem_chartRing_top_of_mem_of_le_of_isStdRg hS hL7 hc hj ha⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) (M : Fin S.dim → ℝ) :
    S.residueEvalInv a ∈ S.chartScaledHenselization c M :=
  CodimOne.CurvesInputs.chartRing_subset_R c M (CodimOne.CurvesInputs.up_mem_chartRing_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hL7 hc h1 hj ha)

theorem _root_.Foliation.CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chartRing_of_coefficientFieldLifts_of_isStdRg {N : ℝ} (hN : S.frame.valuePow N ∈ c.stageRing 0) (M : Fin S.dim → ℝ) : S.liftedMonomial N ∈ S.chartScaledHenselization c M :=
  CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hL7 hc h1 (Nat.zero_le _) hN M

theorem _root_.Foliation.CodimOne.CurvesInputs.chartMonomialCoord_mem_R_of_coefficientFieldLifts_of_isStdRg (i : Fin S.frame.valueRank) (M : Fin S.dim → ℝ) : S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := by
  have hb := hc.isBaseChart
  have : S.frame.valuePow (c.exponent i) ∈ c.stageRing 0 := by
    show c.toBaseChart.monomial i ∈ c.toBaseChart.baseRing
    exact Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  exact CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hL7 hc h1 this M

end Chart

section RFacts

variable (hS : S.IsStandardRings) (h2 : ValuationRingPreimageHenselian S) (h5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
  {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
include h2 h5 hc hM

theorem _root_.Foliation.CodimOne.CurvesInputs.R_le_valuationRingScaledHenselization_of_isStdRg : S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M := (h5 c hc M hM).1

theorem _root_.Foliation.CodimOne.CurvesInputs.R_le_Osh_of_isStdRg : S.chartScaledHenselization c M ≤ S.strictHenselization :=
  (CodimOne.CurvesInputs.R_le_valuationRingScaledHenselization_of_isStdRg h2 h5 hc hM).trans (((h2.2.2.2.2.2.2 M fun i => (hM i).1).2.1.1).trans CodimOne.CurvesInputs.Oc_le_Osh)

theorem _root_.Foliation.CodimOne.CurvesInputs.isHenselianLocalAt_R_of_isStdRg : IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet := (h5 c hc M hM).2.1.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_omega_of_valuationRingPreimageHenselian_of_isStdRg (i : Fin S.dim) : S.residueEval (S.scaledParam M i) = 0 := by
  have h := (h2.2.2.2.2.2.2 M fun i => (hM i).1).2.2.2.1 ⟨S.scaledParam M i, CodimOne.CurvesInputs.omega_mem_valuationRingScaledHenselization M i⟩
  refine h.1 (Ideal.subset_span ⟨i, rfl⟩)

end RFacts

section Lam

variable {R : Subalgebra k E} {bd : Set E}

theorem _root_.Foliation.CodimOne.CurvesInputs.add_mem_logDerivations {V W : Derivation k E E} (hV : V ∈ logDerivations R bd) (hW : W ∈ logDerivations R bd) :
    V + W ∈ logDerivations R bd := by
  refine ⟨fun s hs => R.add_mem (hV.1 s hs) (hW.1 s hs), fun x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := hV.2 x hx
  obtain ⟨g', hg', hgx'⟩ := hW.2 x hx
  exact ⟨g + g', R.add_mem hg hg', by simp [hgx, hgx', mul_add]⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.zero_mem_logDerivations : (0 : Derivation k E E) ∈ logDerivations R bd :=
  ⟨fun _ _ => by simpa using R.zero_mem, fun x _ => ⟨0, R.zero_mem, by simp⟩⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.smul_mem_logDerivations {V : Derivation k E E} (hV : V ∈ logDerivations R bd) {g : E} (hg : g ∈ R) :
    g • V ∈ logDerivations R bd := by
  refine ⟨fun s hs => by simpa using R.mul_mem hg (hV.1 s hs), fun x hx => ?_⟩
  obtain ⟨h, hh, hhx⟩ := hV.2 x hx
  exact ⟨g * h, R.mul_mem hg hh, by simp [hhx]; ring⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.sum_mem_logDerivations {ι : Type*} (s : Finset ι) (V : ι → Derivation k E E) (hV : ∀ i ∈ s, V i ∈ logDerivations R bd) :
    ∑ i ∈ s, V i ∈ logDerivations R bd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact CodimOne.CurvesInputs.zero_mem_logDerivations
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact CodimOne.CurvesInputs.add_mem_logDerivations (hV a (Finset.mem_insert_self a s)) (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

theorem _root_.Foliation.CodimOne.CurvesInputs.sub_mem_logDerivations {V W : Derivation k E E} (hV : V ∈ logDerivations R bd) (hW : W ∈ logDerivations R bd) :
    V - W ∈ logDerivations R bd := by
  have : V - W = V + (-1 : E) • W := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this]
  exact CodimOne.CurvesInputs.add_mem_logDerivations hV (CodimOne.CurvesInputs.smul_mem_logDerivations hW (R.neg_mem R.one_mem))

end Lam

end Foliation.Curves.LocalToGlobal
