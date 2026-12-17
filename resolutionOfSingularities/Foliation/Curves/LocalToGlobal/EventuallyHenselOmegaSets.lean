import Foliation.Curves.LocalToGlobal.StrictHenselEvaluation
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

def _root_.Foliation.Curves.LocalToGlobal.eventuallyInAM (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E :=
  {g | ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) → g ∈ S.valuationRingScaledHenselization M}

theorem _root_.Foliation.Curves.LocalToGlobal.mem_eventuallyInAM_of_forall {g : E} (hg : ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ 0 ≤ M i) → g ∈ S.valuationRingScaledHenselization M) :
    g ∈ Curves.LocalToGlobal.eventuallyInAM S :=
  ⟨0, (divisibleValueGroup S.residueField).zero_mem, le_rfl, hg⟩

theorem _root_.Foliation.Curves.LocalToGlobal.mem_eventuallyInAM_of_mem_Ov {g : E} (hg : g ∈ S.valuationRingLift) : g ∈ Curves.LocalToGlobal.eventuallyInAM S :=
  Curves.LocalToGlobal.mem_eventuallyInAM_of_forall (fun _ _ => Curves.LocalToGlobal.subset_henselizationIn (Or.inl hg))

theorem _root_.Foliation.Curves.LocalToGlobal.exists_bound_eventuallyInAM_finset {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ j ∈ s, g j ∈ Curves.LocalToGlobal.eventuallyInAM S) :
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

theorem _root_.Foliation.Curves.LocalToGlobal.exists_bound_eventuallyInAM_pair {g g' : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) (hg' : g' ∈ Curves.LocalToGlobal.eventuallyInAM S) :
    ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) →
      g ∈ S.valuationRingScaledHenselization M ∧ g' ∈ S.valuationRingScaledHenselization M := by
  obtain ⟨M0, h, h0, hM⟩ := Curves.LocalToGlobal.exists_bound_eventuallyInAM_finset (S := S) (Finset.univ : Finset (Fin 2)) ![g, g'] (by
    intro j _; fin_cases j
    · exact hg
    · exact hg')
  exact ⟨M0, h, h0, fun M hm => ⟨hM M hm 0 (Finset.mem_univ _), hM M hm 1 (Finset.mem_univ _)⟩⟩

theorem _root_.Foliation.Curves.LocalToGlobal.add_mem_eventuallyInAM {g g' : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) (hg' : g' ∈ Curves.LocalToGlobal.eventuallyInAM S) : g + g' ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := Curves.LocalToGlobal.exists_bound_eventuallyInAM_pair hg hg'
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).add_mem (hM M hm).1 (hM M hm).2⟩

theorem _root_.Foliation.Curves.LocalToGlobal.mul_mem_eventuallyInAM {g g' : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) (hg' : g' ∈ Curves.LocalToGlobal.eventuallyInAM S) : g * g' ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := Curves.LocalToGlobal.exists_bound_eventuallyInAM_pair hg hg'
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).mul_mem (hM M hm).1 (hM M hm).2⟩

theorem _root_.Foliation.Curves.LocalToGlobal.algebraMap_mem_eventuallyInAM (c : k) : algebraMap k E c ∈ Curves.LocalToGlobal.eventuallyInAM S := Curves.LocalToGlobal.mem_eventuallyInAM_of_forall (fun M _ => (S.valuationRingScaledHenselization M).algebraMap_mem c)

theorem _root_.Foliation.Curves.LocalToGlobal.zero_mem_eventuallyInAM : (0 : E) ∈ Curves.LocalToGlobal.eventuallyInAM S := by simpa using Curves.LocalToGlobal.algebraMap_mem_eventuallyInAM (S := S) (0 : k)

theorem _root_.Foliation.Curves.LocalToGlobal.one_mem_eventuallyInAM : (1 : E) ∈ Curves.LocalToGlobal.eventuallyInAM S := by simpa using Curves.LocalToGlobal.algebraMap_mem_eventuallyInAM (S := S) (1 : k)

theorem _root_.Foliation.Curves.LocalToGlobal.neg_mem_eventuallyInAM {g : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) : -g ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).neg_mem (hM M hm)⟩

theorem _root_.Foliation.Curves.LocalToGlobal.pow_mem_eventuallyInAM {g : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) (n : ℕ) : g ^ n ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => (S.valuationRingScaledHenselization M).pow_mem (hM M hm) n⟩

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_eventuallyInAM {g : E} (hg : g ∈ Curves.LocalToGlobal.eventuallyInAM S) (hP : g ∉ S.positiveValuationSet) : g⁻¹ ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  obtain ⟨M0, h, h0, hM⟩ := hg
  exact ⟨M0, h, h0, fun M hm => Curves.LocalToGlobal.mem_henselizationIn.2 fun H hO hC hH =>
    Curves.LocalToGlobal.inv_mem_of_isHenselianLocalAt hH (Curves.LocalToGlobal.mem_henselizationIn.1 (hM M hm) H hO hC hH) hP⟩

def _root_.Foliation.Curves.LocalToGlobal.IsInfinitelyXDivisible (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) (g : E) : Prop := ∀ N ∈ divisibleValueGroup S.residueField, 0 ≤ N → S.liftedMonomial (-N) * g ∈ Curves.LocalToGlobal.eventuallyInAM S

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_eventuallyInAM_of_isInfinitelyXDivisible {g : E} (hg : Curves.LocalToGlobal.IsInfinitelyXDivisible S g) : g ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  have := hg 0 (divisibleValueGroup S.residueField).zero_mem le_rfl
  rwa [neg_zero, Curves.LocalToGlobal.X_zero_eq_one_of_isStandard h1 hS, one_mul] at this

omit hS h1 in
theorem _root_.Foliation.Curves.LocalToGlobal.isInfinitelyXDivisible_add {g g' : E} (hg : Curves.LocalToGlobal.IsInfinitelyXDivisible S g) (hg' : Curves.LocalToGlobal.IsInfinitelyXDivisible S g') : Curves.LocalToGlobal.IsInfinitelyXDivisible S (g + g') := fun N hN h0 => by
  rw [mul_add]; exact Curves.LocalToGlobal.add_mem_eventuallyInAM (hg N hN h0) (hg' N hN h0)

omit hS h1 in
theorem _root_.Foliation.Curves.LocalToGlobal.isInfinitelyXDivisible_neg {g : E} (hg : Curves.LocalToGlobal.IsInfinitelyXDivisible S g) : Curves.LocalToGlobal.IsInfinitelyXDivisible S (-g) := fun N hN h0 => by
  rw [mul_neg]; exact Curves.LocalToGlobal.neg_mem_eventuallyInAM (hg N hN h0)

omit hS h1 in
theorem _root_.Foliation.Curves.LocalToGlobal.isInfinitelyXDivisible_zero : Curves.LocalToGlobal.IsInfinitelyXDivisible S 0 := fun N _ _ => by rw [mul_zero]; exact Curves.LocalToGlobal.zero_mem_eventuallyInAM

omit hS h1 in
theorem _root_.Foliation.Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_eventuallyInAM {g u : E} (hg : Curves.LocalToGlobal.IsInfinitelyXDivisible S g) (hu : u ∈ Curves.LocalToGlobal.eventuallyInAM S) : Curves.LocalToGlobal.IsInfinitelyXDivisible S (g * u) := fun N hN h0 => by
  rw [← mul_assoc]; exact Curves.LocalToGlobal.mul_mem_eventuallyInAM (hg N hN h0) hu

theorem _root_.Foliation.Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure {g c : E} (hg : Curves.LocalToGlobal.IsInfinitelyXDivisible S g) (hc : c ∈ S.liftFieldAlgClosure) : Curves.LocalToGlobal.IsInfinitelyXDivisible S (g * c) := fun N hN h0 => by
  obtain ⟨N', hN', h0', hOv⟩ := Curves.LocalToGlobal.exists_X_mul_mem_Ov h1 hS hc
  have hsum : N + N' ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).add_mem hN hN'
  have hx : S.liftedMonomial (-N) = S.liftedMonomial (-(N + N')) * S.liftedMonomial N' := by
    rw [← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS ((divisibleValueGroup S.residueField).neg_mem hsum) hN']; congr 1; ring
  have : S.liftedMonomial (-N) * (g * c) = (S.liftedMonomial (-(N + N')) * g) * (S.liftedMonomial N' * c) := by rw [hx]; ring
  rw [this]; exact Curves.LocalToGlobal.mul_mem_eventuallyInAM (hg _ hsum (by linarith)) (Curves.LocalToGlobal.mem_eventuallyInAM_of_mem_Ov hOv)

theorem _root_.Foliation.Curves.LocalToGlobal.X_mul_mem_eventuallyInAM_of_isInfinitelyXDivisible {r : E} (hr : r ∈ S.strictHenselization) (hd : Curves.LocalToGlobal.IsInfinitelyXDivisible S (r - S.residueEvalInv (S.residueEval r))) {L : ℝ} (hL : L ∈ divisibleValueGroup S.residueField)
    (hb : Real.exp (-L) * ‖S.residueEval r‖ ≤ 1) : S.liftedMonomial L * r ∈ Curves.LocalToGlobal.eventuallyInAM S := by
  have hc := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem r hr)
  have : S.liftedMonomial L * r = S.liftedMonomial L * S.residueEvalInv (S.residueEval r) + (r - S.residueEvalInv (S.residueEval r)) * S.liftedMonomial L := by ring
  rw [this]
  refine Curves.LocalToGlobal.add_mem_eventuallyInAM (Curves.LocalToGlobal.mem_eventuallyInAM_of_mem_Ov (Curves.LocalToGlobal.mem_Ov_of_norm_ev_le_one h1 (Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hL).1 hc.1) ?_ hS))
    (Curves.LocalToGlobal.mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hd (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hL).1))
  rw [hS.residueEval_mul _ (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hL).1.1 _ hc.1.1, norm_mul, (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hL).2, Curves.LocalToGlobal.norm_xpow_eq_exp_neg_of_mem_divisibleValueGroup hS hL, hc.2]
  exact hb

end

def _root_.Foliation.Curves.LocalToGlobal.infinitelyCloseToFTa (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E := {h | h ∈ S.strictHenselization ∧ Curves.LocalToGlobal.IsInfinitelyXDivisible S (h - S.residueEvalInv (S.residueEval h))}

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure {c : E} (hc : c ∈ S.liftFieldAlgClosure) : c ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  refine ⟨hc.1, ?_⟩
  rw [Curves.LocalToGlobal.up_ev_of_mem_liftFieldAlgClosure h1 hS hc, sub_self]; exact Curves.LocalToGlobal.isInfinitelyXDivisible_zero

theorem _root_.Foliation.Curves.LocalToGlobal.param_mem_infinitelyCloseToFTa (i : Fin S.dim) : S.regularParams i ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  refine ⟨Curves.LocalToGlobal.param_mem_strictHensel hS i, ?_⟩
  rw [Curves.LocalToGlobal.ev_param_eq_zero hS, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, sub_zero]
  intro N hN h0
  refine ⟨N, hN, h0, fun M hM => ?_⟩
  rw [Curves.LocalToGlobal.X_neg_mul_param_eq_X_mul_omega h1 hS M i (hM i).1 hN]
  refine (S.valuationRingScaledHenselization M).mul_mem (Curves.LocalToGlobal.subset_henselizationIn (Or.inl ?_)) (Curves.LocalToGlobal.subset_henselizationIn (Or.inr ⟨i, rfl⟩))
  exact Curves.LocalToGlobal.X_mem_Ov_of_nonneg h1 hS ((divisibleValueGroup S.residueField).sub_mem (hM i).1 hN) (by linarith [(hM i).2])

theorem _root_.Foliation.Curves.LocalToGlobal.add_mem_infinitelyCloseToFTa {a b : E} (ha : a ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) (hb : b ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) : a + b ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  refine ⟨S.strictHenselization.add_mem ha.1 hb.1, ?_⟩
  rw [hS.residueEval_add a ha.1 b hb.1, Curves.LocalToGlobal.up_add_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a + b - (S.residueEvalInv (S.residueEval a) + S.residueEvalInv (S.residueEval b)) = (a - S.residueEvalInv (S.residueEval a)) + (b - S.residueEvalInv (S.residueEval b)) := by ring
  rw [this]; exact Curves.LocalToGlobal.isInfinitelyXDivisible_add ha.2 hb.2

theorem _root_.Foliation.Curves.LocalToGlobal.mul_mem_infinitelyCloseToFTa {a b : E} (ha : a ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) (hb : b ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) : a * b ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  refine ⟨S.strictHenselization.mul_mem ha.1 hb.1, ?_⟩
  have hca := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha.1)
  have hcb := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem b hb.1)
  rw [hS.residueEval_mul a ha.1 b hb.1, Curves.LocalToGlobal.up_mul_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a * b - S.residueEvalInv (S.residueEval a) * S.residueEvalInv (S.residueEval b) = (a - S.residueEvalInv (S.residueEval a)) * (b - S.residueEvalInv (S.residueEval b)) +
      (a - S.residueEvalInv (S.residueEval a)) * S.residueEvalInv (S.residueEval b) + (b - S.residueEvalInv (S.residueEval b)) * S.residueEvalInv (S.residueEval a) := by ring
  rw [this]
  exact Curves.LocalToGlobal.isInfinitelyXDivisible_add (Curves.LocalToGlobal.isInfinitelyXDivisible_add (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_eventuallyInAM ha.2 (Curves.LocalToGlobal.mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 hb.2)) (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 ha.2 hcb.1))
    (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hb.2 hca.1)

def _root_.Foliation.Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra : Subalgebra k E where
  carrier := Curves.LocalToGlobal.infinitelyCloseToFTa S
  mul_mem' ha hb := Curves.LocalToGlobal.mul_mem_infinitelyCloseToFTa hS h1 ha hb
  add_mem' ha hb := Curves.LocalToGlobal.add_mem_infinitelyCloseToFTa hS h1 ha hb
  algebraMap_mem' c := Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure hS h1 (Curves.LocalToGlobal.algebraMap_mem_liftFieldAlgClosure h1 c)

theorem _root_.Foliation.Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra_le_strictHensel : Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1 ≤ S.strictHenselization := fun _ h => h.1

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_infinitelyCloseToFTa {h : E} (hh : h ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) (hne : S.residueEval h ≠ 0) : h⁻¹ ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  have hO := hh.1
  have hc := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem h hO)
  set c := S.residueEvalInv (S.residueEval h) with hcdef
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at hc; exact hne hc.2.symm
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at hne; exact hne rfl
  have hinvO : h⁻¹ ∈ S.strictHenselization := Curves.LocalToGlobal.inv_mem_strictHensel_of_ev_ne_zero hS hO hne
  refine ⟨hinvO, ?_⟩
  rw [Curves.LocalToGlobal.ev_inv_of_mem_strictHensel hS hO hinvO hh0, Curves.LocalToGlobal.up_inv_of_mem_Ka h1 hS (hS.residueEval_mem h hO), ← hcdef]
  have hdO : h - c ∈ S.strictHenselization := S.strictHenselization.sub_mem hO hc.1.1
  have hdev : S.residueEval (h - c) = 0 := by rw [Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS hO hc.1.1, hc.2, sub_self]
  have hciO : c⁻¹ ∈ S.strictHenselization := (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hc.1).1
  have hu1 : (1 : E) + (h - c) * c⁻¹ = h * c⁻¹ := by field_simp; ring
  have hid : h⁻¹ - c⁻¹ = -((h - c) * (c⁻¹ * c⁻¹) * (1 + (h - c) * c⁻¹)⁻¹) := by
    rw [hu1]; field_simp; ring
  rw [hid]
  refine Curves.LocalToGlobal.isInfinitelyXDivisible_neg (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_eventuallyInAM (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hh.2 (Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hc.1) (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hc.1)))
    (Curves.LocalToGlobal.inv_mem_eventuallyInAM (Curves.LocalToGlobal.add_mem_eventuallyInAM Curves.LocalToGlobal.one_mem_eventuallyInAM (Curves.LocalToGlobal.mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (Curves.LocalToGlobal.isInfinitelyXDivisible_mul_of_mem_liftFieldAlgClosure hS h1 hh.2 (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hc.1)))) ?_))
  show ¬ ‖S.residueEval (1 + (h - c) * c⁻¹)‖ < 1
  rw [hS.residueEval_add _ S.strictHenselization.one_mem _ (S.strictHenselization.mul_mem hdO hciO), hS.residueEval_mul _ hdO _ hciO, hdev, zero_mul,
    add_zero, Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS, norm_one]
  exact lt_irrefl 1

end

end Foliation.CodimOne.CurvesInputs
