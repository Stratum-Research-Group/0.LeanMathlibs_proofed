import Foliation.Curves.LocalToGlobal.StrictHenselApproximation
import Foliation.Curves.LocalToGlobal.HenselRootsNormBounded
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

def _root_.Foliation.Curves.LocalToGlobal.PassesDown (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) (M0 : ℝ) (h : E) : Prop :=
  ∃ S0 : Finset Ω, (S0 : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧
    ∀ Bq : Subalgebra k Ω, Curves.LocalToGlobal.IsHenselianNormalSubring S Bq → (S0 : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent M0)

theorem _root_.Foliation.Curves.LocalToGlobal.exists_common_finset_of_passesDown_finset {M0 : ℝ} {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ j ∈ s, Curves.LocalToGlobal.PassesDown S M0 (g j)) :
    ∃ S0 : Finset Ω, (S0 : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧
      ∀ Bq : Subalgebra k Ω, Curves.LocalToGlobal.IsHenselianNormalSubring S Bq → (S0 : Set Ω) ⊆ Bq → ∀ j ∈ s, g j ∈ S.subringScaledHenselization Bq (S.constExponent M0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, fun _ _ _ j hj => by simp at hj⟩
  | insert a s ha ih =>
    obtain ⟨T1, hT1, h1⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    obtain ⟨T2, hT2, h2⟩ := hg a (Finset.mem_insert_self a s)
    refine ⟨T1 ∪ T2, by rw [Finset.coe_union]; exact Set.union_subset hT1 hT2, fun Bq hBq hsub j hj => ?_⟩
    rw [Finset.coe_union] at hsub
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h2 Bq hBq (subset_trans Set.subset_union_right hsub)
    · exact h1 Bq hBq (subset_trans Set.subset_union_left hsub) j hj

theorem _root_.Foliation.Curves.LocalToGlobal.exists_common_finset_of_passesDown_pair {M0 : ℝ} {g g' : E} (hg : Curves.LocalToGlobal.PassesDown S M0 g) (hg' : Curves.LocalToGlobal.PassesDown S M0 g') :
    ∃ S0 : Finset Ω, (S0 : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ ∀ Bq : Subalgebra k Ω, Curves.LocalToGlobal.IsHenselianNormalSubring S Bq → (S0 : Set Ω) ⊆ Bq →
      g ∈ S.subringScaledHenselization Bq (S.constExponent M0) ∧ g' ∈ S.subringScaledHenselization Bq (S.constExponent M0) := by
  obtain ⟨S0, h, hM⟩ := Curves.LocalToGlobal.exists_common_finset_of_passesDown_finset (S := S) (M0 := M0) (Finset.univ : Finset (Fin 2)) ![g, g'] (by
    intro j _; fin_cases j
    · exact hg
    · exact hg')
  exact ⟨S0, h, fun Bq hB hs => ⟨hM Bq hB hs 0 (Finset.mem_univ _), hM Bq hB hs 1 (Finset.mem_univ _)⟩⟩

def _root_.Foliation.Curves.LocalToGlobal.passingDownSet (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) (M0 : ℝ) : Set E := {h | h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1 ∧ Curves.LocalToGlobal.PassesDown S M0 h}

section

variable (hS : S.IsStandard) (M0 : ℝ)
include hS

noncomputable def _root_.Foliation.Curves.LocalToGlobal.passingDownSubalgebra : Subalgebra k E where
  carrier := Curves.LocalToGlobal.passingDownSet S M0
  mul_mem' := by
    rintro a b ⟨ha, ha', hpa⟩ ⟨hb, hb', hpb⟩
    refine ⟨S.strictHenselization.mul_mem ha hb, ?_, ?_⟩
    · rw [hS.residueEval_mul a ha b hb, norm_mul]; exact mul_le_one₀ ha' (norm_nonneg _) hb'
    · obtain ⟨S0, hS0, hB⟩ := Curves.LocalToGlobal.exists_common_finset_of_passesDown_pair hpa hpb
      exact ⟨S0, hS0, fun Bq h1 h2 => (S.subringScaledHenselization Bq _).mul_mem (hB Bq h1 h2).1 (hB Bq h1 h2).2⟩
  add_mem' := by
    rintro a b ⟨ha, ha', hpa⟩ ⟨hb, hb', hpb⟩
    refine ⟨S.strictHenselization.add_mem ha hb, ?_, ?_⟩
    · rw [hS.residueEval_add a ha b hb]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' hb')
    · obtain ⟨S0, hS0, hB⟩ := Curves.LocalToGlobal.exists_common_finset_of_passesDown_pair hpa hpb
      exact ⟨S0, hS0, fun Bq h1 h2 => (S.subringScaledHenselization Bq _).add_mem (hB Bq h1 h2).1 (hB Bq h1 h2).2⟩
  algebraMap_mem' c := by
    refine ⟨S.strictHenselization.algebraMap_mem c, ((Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS).algebraMap_mem c).2, ∅, by simp,
      fun Bq _ _ => (S.subringScaledHenselization Bq _).algebraMap_mem c⟩

theorem _root_.Foliation.Curves.LocalToGlobal.passingDownSubalgebra_le_normLeOneSubalgebra : Curves.LocalToGlobal.passingDownSubalgebra hS M0 ≤ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := fun _ h => ⟨h.1, h.2.1⟩

theorem _root_.Foliation.Curves.LocalToGlobal.passingDownSubalgebra_le_strictHensel : Curves.LocalToGlobal.passingDownSubalgebra hS M0 ≤ S.strictHenselization := fun _ h => h.1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_passingDownSubalgebra_of_mem_Ov {h : E} (hh : h ∈ S.valuationRingLift) : h ∈ Curves.LocalToGlobal.passingDownSubalgebra hS M0 := by
  refine ⟨hh.1.1, hh.2.2, {S.residueEval h}, by simpa using hh.2, fun Bq _ hsub => Curves.LocalToGlobal.subset_henselizationIn (Or.inl ?_)⟩
  exact ⟨hh.1, hsub (by simp)⟩

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_passingDownSet {g : E} (hg : g ∈ Curves.LocalToGlobal.passingDownSet S M0) (hP : g ∉ S.positiveValuationSet) : g⁻¹ ∈ Curves.LocalToGlobal.passingDownSet S M0 := by
  obtain ⟨hO, hn, S0, hS0, hB⟩ := hg
  have hP' : 1 ≤ ‖S.residueEval g‖ := not_lt.1 hP
  have hev0 : S.residueEval g ≠ 0 := by intro h0; rw [h0, norm_zero] at hP'; linarith
  have hg0 : g ≠ 0 := by intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at hev0; exact hev0 rfl
  have hiO := Curves.LocalToGlobal.inv_mem_strictHensel_of_ev_ne_zero hS hO hev0
  refine ⟨hiO, ?_, S0, hS0, fun Bq h1 h2 => Curves.LocalToGlobal.mem_henselizationIn.2 fun H hHO hC hH =>
    Curves.LocalToGlobal.inv_mem_of_isHenselianLocalAt hH (Curves.LocalToGlobal.mem_henselizationIn.1 (hB Bq h1 h2) H hHO hC hH) hP⟩
  rw [Curves.LocalToGlobal.ev_inv_of_mem_strictHensel hS hO hiO hg0, norm_inv, le_antisymm hn hP', inv_one]

end

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (M0 : ℝ)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.isHenselianLocalAt_passingDownSubalgebra : Curves.LocalToGlobal.IsHenselianLocalAt (Curves.LocalToGlobal.passingDownSubalgebra hS M0) S.positiveValuationSet := by
  refine Curves.LocalToGlobal.isHenselianLocalAt_of_inv_mem_of_hensel (show ‖S.residueEval 0‖ < 1 by rw [Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS, norm_zero]; exact one_pos)
    (show ¬ ‖S.residueEval 1‖ < 1 by rw [Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS, norm_one]; exact lt_irrefl 1)
    (fun g hg hP => Curves.LocalToGlobal.inv_mem_passingDownSet hS M0 hg hP) (fun a ha b hb hP => ?_) (fun a ha b hb hPa hPb => ?_) ?_
  · show ‖S.residueEval (a * b)‖ < 1
    rw [hS.residueEval_mul a ha.1 b hb.1, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb.2.1) hP
  · show ‖S.residueEval (a + b)‖ < 1
    rw [hS.residueEval_add a ha.1 b hb.1]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hPa hPb)
  · intro f hf a₀ hf0 hf1
    set F := f.map (algebraMap (Curves.LocalToGlobal.passingDownSubalgebra hS M0) E) with hFdef
    have hFm : F.Monic := by rw [hFdef]; exact hf.map _
    have e0 : ((f.eval a₀ : Curves.LocalToGlobal.passingDownSubalgebra hS M0) : E) = F.eval (a₀ : E) := Curves.LocalToGlobal.eval_lift_subalgebra_coe _ f F hFdef.symm a₀
    have e1 : ((f.derivative.eval a₀ : Curves.LocalToGlobal.passingDownSubalgebra hS M0) : E) = F.derivative.eval (a₀ : E) :=
      Curves.LocalToGlobal.derivative_eval_map_subalgebra _ f F hFdef.symm a₀
    have hFcT : ∀ j, F.coeff j ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := fun j => by
      rw [hFdef, coeff_map]; exact ⟨(f.coeff j).2.1, (f.coeff j).2.2.1⟩
    have hd1 : ‖S.residueEval (F.derivative.eval (a₀ : E))‖ = 1 := by
      rw [← e1]; exact le_antisymm ((f.derivative.eval a₀).2.2.1) (not_lt.1 hf1)
    obtain ⟨aC0, haCT, hrootC, haCP⟩ := Curves.LocalToGlobal.exists_hensel_root_mem_normLeOneSubalgebra hS h1 F hFm hFcT (a₀ : E) ⟨a₀.2.1, a₀.2.2.1⟩
      (by rw [← e0]; exact hf0) hd1
    have haCmem : aC0 ∈ S.strictHenselization ∧ ‖S.residueEval aC0‖ ≤ 1 := haCT

    have hFc : ∀ j, F.coeff j ∈ Curves.LocalToGlobal.passingDownSet S M0 := fun j => by rw [hFdef, coeff_map]; exact (f.coeff j).2
    obtain ⟨S1, hS1, hB1⟩ := Curves.LocalToGlobal.exists_common_finset_of_passesDown_finset (S := S) (M0 := M0) (Finset.range (F.natDegree + 1)) F.coeff
      (fun j _ => (hFc j).2.2)
    obtain ⟨S2, hS2, hB2⟩ := a₀.2.2.2
    classical
    refine ⟨⟨aC0, haCmem.1, haCmem.2, S1 ∪ S2,
      by rw [Finset.coe_union]; exact Set.union_subset hS1 hS2, fun Bq hBq hsub => ?_⟩,
      (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra (Curves.LocalToGlobal.passingDownSubalgebra hS M0) f F hFdef.symm _).2 hrootC, haCP⟩
    rw [Finset.coe_union] at hsub
    refine Curves.LocalToGlobal.mem_henselizationIn.2 fun H hHO hC hH => ?_
    have hcH : ∀ j, F.coeff j ∈ H := by
      intro j
      by_cases hj : j ∈ Finset.range (F.natDegree + 1)
      · exact Curves.LocalToGlobal.mem_henselizationIn.1 (hB1 Bq hBq (subset_trans Set.subset_union_left hsub) j hj) H hHO hC hH
      · rw [coeff_eq_zero_of_natDegree_lt (by simp at hj; omega)]; exact H.zero_mem
    have ha₀H : (a₀ : E) ∈ H := Curves.LocalToGlobal.mem_henselizationIn.1 (hB2 Bq hBq (subset_trans Set.subset_union_right hsub)) H hHO hC hH
    obtain ⟨qH, hqH⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem H F hcH
    have hmon : qH.Monic := by
      have hFm : F.Monic := by rw [hFdef]; exact hf.map _
      rw [← hqH] at hFm
      exact Polynomial.monic_of_injective (f := algebraMap H E) Subtype.val_injective hFm
    have hH' := hH
    obtain ⟨instH, hmH⟩ := hH'
    obtain ⟨aH, haH, haH0⟩ := HenselianLocalRing.is_henselian qH hmon ⟨a₀, ha₀H⟩
      ((hmH _).2 (by rw [Curves.LocalToGlobal.eval_lift_subalgebra_coe H qH F hqH]; show F.eval (a₀ : E) ∈ S.positiveValuationSet; rw [← e0]; exact hf0))
      ((Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt ⟨instH, hmH⟩ _).2
        (by rw [Curves.LocalToGlobal.derivative_eval_map_subalgebra H qH F hqH]; show F.derivative.eval (a₀ : E) ∉ S.positiveValuationSet; rw [← e1]; exact hf1))
    have haHP : (aH : E) - (a₀ : E) ∈ S.positiveValuationSet := (hmH _).1 haH0
    have hrootH : F.eval (aH : E) = 0 := (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra H qH F hqH aH).1 haH

    have hHT : ∀ h ∈ H, h ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := fun h hh => ⟨hHO hh, Curves.LocalToGlobal.norm_ev_le_one_of_isHenselianLocalAt hS hHO hH hh⟩
    obtain ⟨qT, hqT⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem (Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS) F (fun j => ⟨(hFc j).1, (hFc j).2.1⟩)
    let yC : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := ⟨aC0, haCmem.1, haCmem.2⟩
    let yH : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := ⟨aH, hHT _ aH.2⟩
    let y0 : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := ⟨a₀, a₀.2.1, a₀.2.2.1⟩
    have hd : ‖Curves.LocalToGlobal.evNormBallRingHom hS (qT.derivative.eval y0)‖ = 1 := by
      rw [Curves.LocalToGlobal.evNormBallRingHom_apply, Curves.LocalToGlobal.derivative_eval_map_subalgebra _ qT F hqT y0]; exact hd1
    have huniq := Curves.LocalToGlobal.hensel_root_unique_of_norm_lt_one (Curves.LocalToGlobal.evNormBallRingHom hS) (Curves.LocalToGlobal.norm_evNormBallRingHom_le_one hS) qT y0 yC yH
      ((Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra _ qT F hqT yC).2 hrootC) ((Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra _ qT F hqT yH).2 hrootH)
      (by rw [Curves.LocalToGlobal.evNormBallRingHom_apply]; exact haCP) (by rw [Curves.LocalToGlobal.evNormBallRingHom_apply]; exact haHP) hd
    have : aC0 = aH := congrArg Subtype.val huniq
    rw [this]; exact aH.2

theorem _root_.Foliation.Curves.LocalToGlobal.valuationRingScaledHenselization_cst_le_passingDownSubalgebra (hM0 : M0 ∈ divisibleValueGroup S.residueField) : S.valuationRingScaledHenselization (S.constExponent M0) ≤ Curves.LocalToGlobal.passingDownSubalgebra hS M0 := by
  intro h hh
  refine Curves.LocalToGlobal.mem_henselizationIn.1 hh (Curves.LocalToGlobal.passingDownSubalgebra hS M0) (Curves.LocalToGlobal.passingDownSubalgebra_le_strictHensel hS M0) ?_ (Curves.LocalToGlobal.isHenselianLocalAt_passingDownSubalgebra hS h1 M0)
  rintro x (hx | ⟨i, rfl⟩)
  · exact Curves.LocalToGlobal.mem_passingDownSubalgebra_of_mem_Ov hS M0 hx
  · have hXi := Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hM0).1
    have hO : S.scaledParam (S.constExponent M0) i ∈ S.strictHenselization := by
      show S.regularParams i / S.liftedMonomial M0 ∈ S.strictHenselization
      rw [div_eq_mul_inv]; exact S.strictHenselization.mul_mem (Curves.LocalToGlobal.param_mem_strictHensel hS i) hXi.1
    have hev : S.residueEval (S.scaledParam (S.constExponent M0) i) = 0 := by
      show S.residueEval (S.regularParams i / S.liftedMonomial M0) = 0
      rw [div_eq_mul_inv, hS.residueEval_mul _ (Curves.LocalToGlobal.param_mem_strictHensel hS i) _ hXi.1, Curves.LocalToGlobal.ev_param_eq_zero hS, zero_mul]
    exact ⟨hO, by rw [hev, norm_zero]; exact zero_le_one, ∅, by simp,
      fun Bq _ _ => Curves.LocalToGlobal.subset_henselizationIn (Or.inr ⟨i, rfl⟩)⟩

end

theorem _root_.Foliation.Curves.LocalToGlobal.scaledHenselizationPassesDown_of_coefficientFieldLifts (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) : Curves.LocalToGlobal.ScaledHenselizationPassesDown S := by
  refine ⟨fun M0 hM0 h hh => (Curves.LocalToGlobal.valuationRingScaledHenselization_cst_le_passingDownSubalgebra hS h1 M0 hM0 hh).2.2, ?_⟩
  intro M0 M hM0 hM Bq _ hx z hz
  refine Curves.LocalToGlobal.mem_henselizationIn.2 fun H hHO hC hH => Curves.LocalToGlobal.mem_henselizationIn.1 hz H hHO ?_ hH
  rintro y (hy | ⟨i, rfl⟩)
  · exact hC (Or.inl hy)
  · have hsub : M i - M0 ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).sub_mem (hM i) hM0
    have hXs := Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hsub
    have he : S.scaledParam (S.constExponent M0) i = S.liftedMonomial (M i - M0) * S.scaledParam M i := by
      show S.regularParams i / S.liftedMonomial M0 = S.liftedMonomial (M i - M0) * (S.regularParams i / S.liftedMonomial (M i))
      have hXM : S.liftedMonomial (M i - M0) * (S.liftedMonomial (M i))⁻¹ = (S.liftedMonomial M0)⁻¹ := by
        rw [← Curves.LocalToGlobal.X_neg_eq_inv_of_mem_divisibleValueGroup h1 hS (hM i), ← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS hsub ((divisibleValueGroup S.residueField).neg_mem (hM i)), ← Curves.LocalToGlobal.X_neg_eq_inv_of_mem_divisibleValueGroup h1 hS hM0]
        congr 1; ring
      rw [div_eq_mul_inv, div_eq_mul_inv, ← hXM]; ring
    rw [he]
    refine H.mul_mem (hC (Or.inl ⟨hXs.1, ?_⟩)) (hC (Or.inr ⟨i, rfl⟩))
    rw [hXs.2]; exact hx i

end Foliation.CodimOne.CurvesInputs
