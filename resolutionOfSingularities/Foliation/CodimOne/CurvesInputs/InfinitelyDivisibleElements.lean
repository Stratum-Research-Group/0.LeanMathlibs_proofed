import Foliation.CodimOne.CurvesInputs.HenselianSubalgebraBasics
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

def eventuallyInAM (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E :=
  {g | ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) → g ∈ S.valuationRingScaledHenselization M}

theorem mem_eventuallyInAM_of_forall {g : E} (hg : ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ 0 ≤ M i) → g ∈ S.valuationRingScaledHenselization M) :
    g ∈ eventuallyInAM S :=
  ⟨0, (divisibleValueGroup S.residueField).zero_mem, le_rfl, hg⟩

theorem mem_eventuallyInAM_of_mem_Ov {g : E} (hg : g ∈ S.valuationRingLift) : g ∈ eventuallyInAM S :=
  mem_eventuallyInAM_of_forall (fun _ _ => subset_henselizationIn (Or.inl hg))

theorem exists_bound_forall_mem_valuationRingScaledHenselization_of_finset {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ j ∈ s, g j ∈ eventuallyInAM S) :
    ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) →
      ∀ j ∈ s, g j ∈ S.valuationRingScaledHenselization M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, (divisibleValueGroup S.residueField).zero_mem, le_rfl, fun _ _ j hj => by simp at hj⟩
  | insert a s ha ih =>
    obtain ⟨M1, h1, h10, hM1⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    obtain ⟨M2, h2, h20, hM2⟩ := hg a (Finset.mem_insert_self a s)
    refine ⟨max M1 M2, ?_, le_max_of_le_left h10, fun M hM j hj => ?_⟩
    · rcases max_choice M1 M2 with h | h <;> rw [h] <;> assumption
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hM2 M fun i => ⟨(hM i).1, le_trans (le_max_right _ _) (hM i).2⟩
      · exact hM1 M (fun i => ⟨(hM i).1, le_trans (le_max_left _ _) (hM i).2⟩) j hj

theorem exists_bound_mem_valuationRingScaledHenselization_of_two {g g' : E} (hg : g ∈ eventuallyInAM S) (hg' : g' ∈ eventuallyInAM S) :
    ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) →
      g ∈ S.valuationRingScaledHenselization M ∧ g' ∈ S.valuationRingScaledHenselization M := by
  obtain ⟨M0, h, h0, hM⟩ := exists_bound_forall_mem_valuationRingScaledHenselization_of_finset (S := S) (Finset.univ : Finset (Fin 2)) ![g, g'] (by
    intro j _; fin_cases j
    · exact hg
    · exact hg')
  exact ⟨M0, h, h0, fun M hm => ⟨hM M hm 0 (Finset.mem_univ _), hM M hm 1 (Finset.mem_univ _)⟩⟩

theorem add_mem_eventuallyInAM {g g' : E} (hg : g ∈ eventuallyInAM S) (hg' : g' ∈ eventuallyInAM S) : g + g' ∈ eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := exists_bound_mem_valuationRingScaledHenselization_of_two hg hg'
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).add_mem (hM M hm).1 (hM M hm).2⟩

theorem mul_mem_eventuallyInAM {g g' : E} (hg : g ∈ eventuallyInAM S) (hg' : g' ∈ eventuallyInAM S) : g * g' ∈ eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := exists_bound_mem_valuationRingScaledHenselization_of_two hg hg'
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).mul_mem (hM M hm).1 (hM M hm).2⟩

theorem algebraMap_mem_eventuallyInAM (c : k) : algebraMap k E c ∈ eventuallyInAM S := mem_eventuallyInAM_of_forall (fun M _ => (S.valuationRingScaledHenselization M).algebraMap_mem c)

theorem zero_mem_eventuallyInAM : (0 : E) ∈ eventuallyInAM S := by simpa using algebraMap_mem_eventuallyInAM (S := S) (0 : k)

theorem one_mem_eventuallyInAM : (1 : E) ∈ eventuallyInAM S := by simpa using algebraMap_mem_eventuallyInAM (S := S) (1 : k)

theorem neg_mem_eventuallyInAM {g : E} (hg : g ∈ eventuallyInAM S) : -g ∈ eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).neg_mem (hM M hm)⟩

theorem pow_mem_eventuallyInAM {g : E} (hg : g ∈ eventuallyInAM S) (n : ℕ) : g ^ n ∈ eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).pow_mem (hM M hm) n⟩

theorem inv_mem_eventuallyInAM_of_not_mem_Pw {g : E} (hg : g ∈ eventuallyInAM S) (hP : g ∉ S.positiveValuationSet) : g⁻¹ ∈ eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => mem_henselizationIn_iff.2 fun H hO hC hH =>
    inv_mem_of_isHenselianLocalAt_of_not_mem hH (mem_henselizationIn_iff.1 (hM M hm) H hO hC hH) hP⟩

def IsInfinitelyXDivisible (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) (g : E) : Prop := ∀ N ∈ divisibleValueGroup S.residueField, 0 ≤ N → S.liftedMonomial (-N) * g ∈ eventuallyInAM S

section

variable (hS : S.IsStandardRings) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem mem_eventuallyInAM_of_isInfinitelyXDivisible {g : E} (hg : IsInfinitelyXDivisible S g) : g ∈ eventuallyInAM S := by
  have := hg 0 (divisibleValueGroup S.residueField).zero_mem le_rfl
  rwa [neg_zero, xpow_zero_eq_one h1 hS, one_mul] at this

omit hS h1 in
theorem isInfinitelyXDivisible_add {g g' : E} (hg : IsInfinitelyXDivisible S g) (hg' : IsInfinitelyXDivisible S g') : IsInfinitelyXDivisible S (g + g') := fun N hN h0 => by
  rw [mul_add]; exact add_mem_eventuallyInAM (hg N hN h0) (hg' N hN h0)

omit hS h1 in
theorem isInfinitelyXDivisible_neg {g : E} (hg : IsInfinitelyXDivisible S g) : IsInfinitelyXDivisible S (-g) := fun N hN h0 => by
  rw [mul_neg]; exact neg_mem_eventuallyInAM (hg N hN h0)

omit hS h1 in
theorem isInfinitelyXDivisible_zero : IsInfinitelyXDivisible S 0 := fun N _ _ => by rw [mul_zero]; exact zero_mem_eventuallyInAM

omit hS h1 in
theorem isInfinitelyXDivisible_mul_of_mem_eventuallyInAM {g u : E} (hg : IsInfinitelyXDivisible S g) (hu : u ∈ eventuallyInAM S) : IsInfinitelyXDivisible S (g * u) := fun N hN h0 => by
  rw [← mul_assoc]; exact mul_mem_eventuallyInAM (hg N hN h0) hu

theorem isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure {g c : E} (hg : IsInfinitelyXDivisible S g) (hc : c ∈ S.liftFieldAlgClosure) : IsInfinitelyXDivisible S (g * c) := fun N hN h0 => by
  obtain ⟨N', hN', h0', hOv⟩ := exists_xpow_mul_mem_Ov h1 hS hc
  have hsum : N + N' ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).add_mem hN hN'
  have hx : S.liftedMonomial (-N) = S.liftedMonomial (-(N + N')) * S.liftedMonomial N' := by
    rw [← xpow_add_of_mem_valueGroup h1 hS ((divisibleValueGroup S.residueField).neg_mem hsum) hN']; congr 1; ring
  have : S.liftedMonomial (-N) * (g * c) = (S.liftedMonomial (-(N + N')) * g) * (S.liftedMonomial N' * c) := by rw [hx]; ring
  rw [this]; exact mul_mem_eventuallyInAM (hg _ hsum (by linarith)) (mem_eventuallyInAM_of_mem_Ov hOv)

theorem xpow_mul_mem_eventuallyInAM {r : E} (hr : r ∈ S.strictHenselization) (hd : IsInfinitelyXDivisible S (r - S.residueEvalInv (S.residueEval r))) {L : ℝ} (hL : L ∈ divisibleValueGroup S.residueField)
    (hb : Real.exp (-L) * ‖S.residueEval r‖ ≤ 1) : S.liftedMonomial L * r ∈ eventuallyInAM S := by
  have hc := up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.residueEval_mem r hr)
  have : S.liftedMonomial L * r = S.liftedMonomial L * S.residueEvalInv (S.residueEval r) + (r - S.residueEvalInv (S.residueEval r)) * S.liftedMonomial L := by ring
  rw [this]
  refine add_mem_eventuallyInAM (mem_eventuallyInAM_of_mem_Ov (mem_Ov_of_mem_liftFieldAlgClosure_of_norm_ev_le_one h1 (mul_mem_liftFieldAlgClosure h1 (xpow_mem_liftFieldAlgClosure_and_ev_xpow h1 hS hL).1 hc.1) ?_ hS))
    (mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hd (xpow_mem_liftFieldAlgClosure_and_ev_xpow h1 hS hL).1))
  rw [hS.residueEval_mul _ (xpow_mem_liftFieldAlgClosure_and_ev_xpow h1 hS hL).1.1 _ hc.1.1, norm_mul, (xpow_mem_liftFieldAlgClosure_and_ev_xpow h1 hS hL).2, norm_frame_xpow_eq_exp_neg hS hL, hc.2]
  exact hb

end

def infinitelyCloseToFTa (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E := {h | h ∈ S.strictHenselization ∧ IsInfinitelyXDivisible S (h - S.residueEvalInv (S.residueEval h))}

section

variable (hS : S.IsStandardRings) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure {c : E} (hc : c ∈ S.liftFieldAlgClosure) : c ∈ infinitelyCloseToFTa S := by
  refine ⟨hc.1, ?_⟩
  rw [up_ev_of_mem_liftFieldAlgClosure h1 hS hc, sub_self]; exact isInfinitelyXDivisible_zero

theorem param_mem_infinitelyCloseToFTa (i : Fin S.dim) : S.regularParams i ∈ infinitelyCloseToFTa S := by
  refine ⟨param_mem_strictHensel hS i, ?_⟩
  rw [ev_param_eq_zero hS, up_zero_eq_zero h1 hS, sub_zero]
  intro N hN h0
  refine ⟨N, hN, h0, fun M hM => ?_⟩
  rw [xpow_neg_mul_param_eq_xpow_sub_mul_omega h1 hS M i (hM i).1 hN]
  refine (S.valuationRingScaledHenselization M).mul_mem (subset_henselizationIn (Or.inl ?_)) (subset_henselizationIn (Or.inr ⟨i, rfl⟩))
  exact xpow_mem_Ov_of_nonneg h1 hS ((divisibleValueGroup S.residueField).sub_mem (hM i).1 hN) (by linarith [(hM i).2])

theorem add_mem_infinitelyCloseToFTa {a b : E} (ha : a ∈ infinitelyCloseToFTa S) (hb : b ∈ infinitelyCloseToFTa S) : a + b ∈ infinitelyCloseToFTa S := by
  refine ⟨S.strictHenselization.add_mem ha.1 hb.1, ?_⟩
  rw [hS.residueEval_add a ha.1 b hb.1, up_add_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a + b - (S.residueEvalInv (S.residueEval a) + S.residueEvalInv (S.residueEval b)) = (a - S.residueEvalInv (S.residueEval a)) + (b - S.residueEvalInv (S.residueEval b)) := by ring
  rw [this]; exact isInfinitelyXDivisible_add ha.2 hb.2

theorem mul_mem_infinitelyCloseToFTa {a b : E} (ha : a ∈ infinitelyCloseToFTa S) (hb : b ∈ infinitelyCloseToFTa S) : a * b ∈ infinitelyCloseToFTa S := by
  refine ⟨S.strictHenselization.mul_mem ha.1 hb.1, ?_⟩
  have hca := up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.residueEval_mem a ha.1)
  have hcb := up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.residueEval_mem b hb.1)
  rw [hS.residueEval_mul a ha.1 b hb.1, up_mul_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a * b - S.residueEvalInv (S.residueEval a) * S.residueEvalInv (S.residueEval b) = (a - S.residueEvalInv (S.residueEval a)) * (b - S.residueEvalInv (S.residueEval b)) +
      (a - S.residueEvalInv (S.residueEval a)) * S.residueEvalInv (S.residueEval b) + (b - S.residueEvalInv (S.residueEval b)) * S.residueEvalInv (S.residueEval a) := by ring
  rw [this]
  exact isInfinitelyXDivisible_add (isInfinitelyXDivisible_add (isInfinitelyXDivisible_mul_of_mem_eventuallyInAM ha.2 (mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 hb.2)) (isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 ha.2 hcb.1))
    (isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hb.2 hca.1)

def infinitelyCloseToFTaSubalgebra : Subalgebra k E where
  carrier := infinitelyCloseToFTa S
  mul_mem' ha hb := mul_mem_infinitelyCloseToFTa hS h1 ha hb
  add_mem' ha hb := add_mem_infinitelyCloseToFTa hS h1 ha hb
  algebraMap_mem' c := mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure hS h1 (algebraMap_mem_liftFieldAlgClosure h1 c)

theorem infinitelyCloseToFTaSubalgebra_le_strictHensel : infinitelyCloseToFTaSubalgebra hS h1 ≤ S.strictHenselization := fun _ h => h.1

theorem inv_mem_infinitelyCloseToFTa {h : E} (hh : h ∈ infinitelyCloseToFTa S) (hne : S.residueEval h ≠ 0) : h⁻¹ ∈ infinitelyCloseToFTa S := by
  have hO := hh.1
  have hc := up_mem_liftFieldAlgClosure_and_ev_up h1 (hS.residueEval_mem h hO)
  set c := S.residueEvalInv (S.residueEval h) with hcdef
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg' hS] at hc; exact hne hc.2.symm
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStdRg' hS] at hne; exact hne rfl
  have hinvO : h⁻¹ ∈ S.strictHenselization := inv_mem_strictHensel_of_ev_ne_zero hS hO hne
  refine ⟨hinvO, ?_⟩
  rw [ev_inv_of_mem_strictHensel hS hO hinvO hh0, up_inv_of_mem_Ka h1 hS (hS.residueEval_mem h hO), ← hcdef]
  have hdO : h - c ∈ S.strictHenselization := S.strictHenselization.sub_mem hO hc.1.1
  have hdev : S.residueEval (h - c) = 0 := by rw [ev_sub_of_mem_strictHensel hS hO hc.1.1, hc.2, sub_self]
  have hciO : c⁻¹ ∈ S.strictHenselization := (inv_mem_liftFieldAlgClosure h1 hc.1).1
  have hu1 : (1 : E) + (h - c) * c⁻¹ = h * c⁻¹ := by field_simp; ring
  have hid : h⁻¹ - c⁻¹ = -((h - c) * (c⁻¹ * c⁻¹) * (1 + (h - c) * c⁻¹)⁻¹) := by
    rw [hu1]; field_simp; ring
  rw [hid]
  refine isInfinitelyXDivisible_neg (isInfinitelyXDivisible_mul_of_mem_eventuallyInAM (isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hh.2 (mul_mem_liftFieldAlgClosure h1 (inv_mem_liftFieldAlgClosure h1 hc.1) (inv_mem_liftFieldAlgClosure h1 hc.1)))
    (inv_mem_eventuallyInAM_of_not_mem_Pw (add_mem_eventuallyInAM one_mem_eventuallyInAM (mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hh.2 (inv_mem_liftFieldAlgClosure h1 hc.1)))) ?_))
  show ¬ ‖S.residueEval (1 + (h - c) * c⁻¹)‖ < 1
  rw [hS.residueEval_add _ S.strictHenselization.one_mem _ (S.strictHenselization.mul_mem hdO hciO), hS.residueEval_mul _ hdO _ hciO, hdev, zero_mul,
    add_zero, Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStdRg' hS, norm_one]
  exact lt_irrefl 1

end

end Foliation.CodimOne.CurvesInputs
