import Foliation.Curves.LocalToGlobal.EventuallyHenselOmegaSets
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_hensel_root {F : E[X]} (hF : ∀ i, F.coeff i ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S) {a : E} (ha : a ∈ S.strictHenselization)
    (hroot : F.eval a = 0) (hd : S.residueEval (F.derivative.eval a) ≠ 0) : a ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
  refine ⟨ha, ?_⟩
  intro N hN hN0
  obtain ⟨qO, hqO⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem S.strictHenselization F (fun i => (hF i).1)
  obtain ⟨qR, hqR⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) F hF
  have hc := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha)
  set c := S.residueEvalInv (S.residueEval a) with hcdef
  have hcR : c ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure hS h1 hc.1
  set b := a - c with hbdef
  have hbO : b ∈ S.strictHenselization := S.strictHenselization.sub_mem ha hc.1.1
  have hbev : S.residueEval b = 0 := by rw [hbdef, Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS ha hc.1.1, hc.2, sub_self]
  have hevF : ∀ y ∈ S.strictHenselization, S.residueEval (F.eval y) = (qO.map (Curves.LocalToGlobal.evRingHom hS)).eval (S.residueEval y) := fun y hy => by
    have := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS qO ⟨y, hy⟩; rwa [hqO] at this
  have hevF' : ∀ y ∈ S.strictHenselization, S.residueEval (F.derivative.eval y) =
      (qO.derivative.map (Curves.LocalToGlobal.evRingHom hS)).eval (S.residueEval y) := fun y hy => by
    have := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS qO.derivative ⟨y, hy⟩; rwa [← derivative_map, hqO] at this
  set G := taylor c F with hGdef
  have hGR : ∀ j, G.coeff j ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := by
    intro j
    have : G = (taylor (⟨c, hcR⟩ : Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) qR).map (algebraMap (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) E) := by
      rw [map_taylor, hqR]; rfl
    rw [this, coeff_map]; exact ((taylor (⟨c, hcR⟩ : Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) qR).coeff j).2
  have hGb : G.eval b = 0 := by rw [hGdef, taylor_eval, hbdef, sub_add_cancel, hroot]
  have hg0 : G.coeff 0 = F.eval c := taylor_coeff_zero _ _
  have hg1 : G.coeff 1 = F.derivative.eval c := taylor_coeff_one _ _
  have hev0 : S.residueEval (G.coeff 0) = 0 := by
    rw [hg0, hevF c hc.1.1, hc.2, ← hevF a ha, hroot, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS]
  have hev1 : S.residueEval (G.coeff 1) ≠ 0 := by
    rw [hg1, hevF' c hc.1.1, hc.2, ← hevF' a ha]; exact hd
  set g1 := G.coeff 1 with hg1def
  have hg1R : g1 ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := hGR 1
  have hg1i : g1⁻¹ ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := Curves.LocalToGlobal.inv_mem_infinitelyCloseToFTa hS h1 hg1R hev1
  have hg10 : g1 ≠ 0 := by intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at hev1; exact hev1 rfl
  set D := G.natDegree
  have hrR : ∀ j, G.coeff j * g1⁻¹ ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := fun j => Curves.LocalToGlobal.mul_mem_infinitelyCloseToFTa hS h1 (hGR j) hg1i
  set Cb := ∑ j ∈ Finset.range (D + 1), ‖S.residueEval (G.coeff j * g1⁻¹)‖ with hCb
  obtain ⟨L0, hL0, hL00, hL0b⟩ := Curves.LocalToGlobal.exists_divisibleValueGroup_exp_neg_mul_lt_one hS Cb
  set L := L0 + N with hLdef
  have hL : L ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).add_mem hL0 hN
  have hLge : 0 ≤ L := by linarith
  have hexp : Real.exp (-L) ≤ Real.exp (-L0) := Real.exp_le_exp.2 (by linarith)
  have hXL := Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hL
  set XL := S.liftedMonomial L with hXLdef
  have hXL0 : XL ≠ 0 := Curves.LocalToGlobal.X_ne_zero_of_mem_divisibleValueGroup h1 hS hL
  have hXLi : XL⁻¹ = S.liftedMonomial (-L) := (Curves.LocalToGlobal.X_neg_eq_inv_of_mem_divisibleValueGroup h1 hS hL).symm
  set γ : ℕ → E := fun j => G.coeff j * XL ^ j * (XL * g1)⁻¹ with hγdef
  set G1 := C ((XL * g1)⁻¹) * G.comp (C XL * X) with hG1def
  have hG1c : ∀ j, G1.coeff j = γ j := by
    intro j; rw [hG1def, coeff_C_mul, comp_C_mul_X_coeff, hγdef]; ring
  have hG1e : ∀ y, G1.eval y = (XL * g1)⁻¹ * G.eval (XL * y) := by
    intro y; simp [hG1def, eval_comp]

  have hγ : ∀ j ∈ Finset.range (D + 1), γ j ∈ Curves.LocalToGlobal.eventuallyInAM S := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · have hq := hrR 0
        have hqev : S.residueEval (G.coeff 0 * g1⁻¹) = 0 := by
          rw [hS.residueEval_mul _ (hGR 0).1 _ hg1i.1, hev0, zero_mul]
        have := hq.2 L hL hLge
        rw [hqev, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, sub_zero] at this
        have he : γ 0 = S.liftedMonomial (-L) * (G.coeff 0 * g1⁻¹) := by
          rw [hγdef, ← hXLi]; field_simp
        rw [he]; exact this
      · have he : γ 1 = 1 := by
          show G.coeff 1 * XL ^ 1 * (XL * g1)⁻¹ = 1
          rw [← hg1def]; field_simp
        rw [he]; exact Curves.LocalToGlobal.one_mem_eventuallyInAM
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have he : γ (m + 2) = XL ^ m * (XL * (G.coeff (m + 2) * g1⁻¹)) := by
        show G.coeff (m + 2) * XL ^ (m + 2) * (XL * g1)⁻¹ = _
        field_simp; ring
      rw [he]
      refine Curves.LocalToGlobal.mul_mem_eventuallyInAM (Curves.LocalToGlobal.pow_mem_eventuallyInAM (Curves.LocalToGlobal.mem_eventuallyInAM_of_mem_Ov (Curves.LocalToGlobal.X_mem_Ov_of_nonneg h1 hS hL hLge)) _)
        (Curves.LocalToGlobal.X_mul_mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (hrR (m + 2)).1 (hrR (m + 2)).2 hL ?_)
      have hle : ‖S.residueEval (G.coeff (m + 2) * g1⁻¹)‖ ≤ Cb :=
        Finset.single_le_sum (f := fun j => ‖S.residueEval (G.coeff j * g1⁻¹)‖) (fun _ _ => norm_nonneg _) hj
      calc Real.exp (-L) * ‖S.residueEval (G.coeff (m + 2) * g1⁻¹)‖ ≤ Real.exp (-L0) * Cb :=
            mul_le_mul hexp hle (norm_nonneg _) (Real.exp_pos _).le
        _ ≤ 1 := hL0b.le
  obtain ⟨M0, hM0, hM00, hMγ⟩ := Curves.LocalToGlobal.exists_bound_eventuallyInAM_finset (Finset.range (D + 1)) γ hγ
  refine ⟨M0, hM0, hM00, fun M hM => Curves.LocalToGlobal.mem_henselizationIn.2 fun H hO hC hH => ?_⟩
  have hγH : ∀ j, γ j ∈ H := by
    intro j
    by_cases hj : j ∈ Finset.range (D + 1)
    · exact Curves.LocalToGlobal.mem_henselizationIn.1 (hMγ M hM j hj) H hO hC hH
    · have : G.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by simp at hj; omega)
      rw [hγdef]; simp only [this, zero_mul]; exact H.zero_mem
  obtain ⟨qH, hqH⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem H G1 (fun j => by rw [hG1c]; exact hγH j)
  have hH' := hH
  obtain ⟨inst, hm⟩ := hH'
  have hγ0 : S.residueEval (γ 0) = 0 := by
    have he : γ 0 = S.liftedMonomial (-L) * (G.coeff 0 * g1⁻¹) := by rw [hγdef, ← hXLi]; field_simp
    rw [he, hS.residueEval_mul _ (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ((divisibleValueGroup S.residueField).neg_mem hL)).1.1 _ (hrR 0).1,
      hS.residueEval_mul _ (hGR 0).1 _ hg1i.1, hev0, zero_mul, mul_zero]
  have hγ1 : γ 1 = 1 := by
    show G.coeff 1 * XL ^ 1 * (XL * g1)⁻¹ = 1
    rw [← hg1def]; field_simp
  have hq0 : qH.eval 0 ∈ IsLocalRing.maximalIdeal H := by
    refine (hm _).2 ?_
    show ‖S.residueEval ((qH.eval 0 : H) : E)‖ < 1
    rw [Curves.LocalToGlobal.eval_lift_subalgebra_coe H qH G1 hqH 0, ZeroMemClass.coe_zero, ← coeff_zero_eq_eval_zero, hG1c, hγ0, norm_zero]
    exact one_pos
  have hq1 : qH.derivative.eval 0 = 1 := by
    apply Subtype.ext
    rw [Curves.LocalToGlobal.derivative_eval_map_subalgebra H qH G1 hqH 0, ZeroMemClass.coe_zero, ← coeff_zero_eq_eval_zero, coeff_derivative,
      hG1c, zero_add, hγ1]
    simp
  obtain ⟨Y, hYr, hY0⟩ := Algebra.exists_root_of_henselian_nonmonic qH 0 hq0 (by rw [hq1]; exact isUnit_one)
  have hYn : ‖S.residueEval (Y : E)‖ < 1 := by
    have := (hm _).1 hY0; rw [sub_zero] at this; exact this
  have hYG : G1.eval (Y : E) = 0 := (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra H qH G1 hqH Y).1 hYr

  have hHT : ∀ h ∈ H, h ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := fun h hh => ⟨hO hh, Curves.LocalToGlobal.norm_ev_le_one_of_isHenselianLocalAt hS hO hH hh⟩
  obtain ⟨qT, hqT⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem (Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS) G1 (fun j => hHT _ (by rw [hG1c]; exact hγH j))
  have hXnL := Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ((divisibleValueGroup S.residueField).neg_mem hL)
  have hybO : S.liftedMonomial (-L) * b ∈ S.strictHenselization := S.strictHenselization.mul_mem hXnL.1.1 hbO
  have hybev : S.residueEval (S.liftedMonomial (-L) * b) = 0 := by rw [hS.residueEval_mul _ hXnL.1.1 _ hbO, hbev, mul_zero]
  let y : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := ⟨Y, hHT _ Y.2⟩
  let yb : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS := ⟨S.liftedMonomial (-L) * b, hybO, by rw [hybev, norm_zero]; exact zero_le_one⟩
  have hry : qT.IsRoot y := (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra _ qT G1 hqT y).2 hYG
  have hryb : qT.IsRoot yb := by
    refine (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra _ qT G1 hqT yb).2 ?_
    show G1.eval (S.liftedMonomial (-L) * b) = 0
    rw [hG1e, ← mul_assoc, ← hXLi, mul_inv_cancel₀ hXL0, one_mul, hGb, mul_zero]
  have hqT1 : qT.derivative.eval 0 = 1 := by
    apply Subtype.ext
    rw [Curves.LocalToGlobal.derivative_eval_map_subalgebra _ qT G1 hqT 0, ZeroMemClass.coe_zero, ← coeff_zero_eq_eval_zero, coeff_derivative,
      hG1c, zero_add, hγ1]
    simp
  have huniq := Curves.LocalToGlobal.hensel_root_unique_of_norm_lt_one (Curves.LocalToGlobal.evNormBallRingHom hS) (Curves.LocalToGlobal.norm_evNormBallRingHom_le_one hS) qT 0 y yb hry hryb
    (by rw [sub_zero, Curves.LocalToGlobal.evNormBallRingHom_apply]; exact hYn)
    (by rw [sub_zero, Curves.LocalToGlobal.evNormBallRingHom_apply]; show ‖S.residueEval (S.liftedMonomial (-L) * b)‖ < 1; rw [hybev, norm_zero]; exact one_pos)
    (by rw [hqT1, _root_.map_one, norm_one])
  have hYeq : (Y : E) = S.liftedMonomial (-L) * b := congrArg Subtype.val huniq
  have hsplit : S.liftedMonomial (-N) * (a - S.residueEvalInv (S.residueEval a)) = S.liftedMonomial (L - N) * (Y : E) := by
    rw [hYeq, ← hcdef, ← hbdef, ← mul_assoc, ← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS ((divisibleValueGroup S.residueField).sub_mem hL hN)
      ((divisibleValueGroup S.residueField).neg_mem hL)]
    congr 2; ring
  rw [hsplit]
  refine H.mul_mem (hC (Or.inl (Curves.LocalToGlobal.X_mem_Ov_of_nonneg h1 hS ((divisibleValueGroup S.residueField).sub_mem hL hN) (by linarith)))) Y.2

end

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.isHenselianLocalAt_infinitelyCloseToFTaSubalgebra : Curves.LocalToGlobal.IsHenselianLocalAt (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) S.residueEvalKernel := by
  refine Curves.LocalToGlobal.isHenselianLocalAt_of_inv_mem_of_hensel (show S.residueEval 0 = 0 from Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS)
    (show ¬ S.residueEval 1 = 0 by rw [Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS]; exact one_ne_zero)
    (fun g hg hP => Curves.LocalToGlobal.inv_mem_infinitelyCloseToFTa hS h1 hg hP) (fun a ha b hb hP => ?_) (fun a ha b hb hPa hPb => ?_) ?_
  · show S.residueEval (a * b) = 0
    rw [hS.residueEval_mul a ha.1 b hb.1, show S.residueEval a = 0 from hP, zero_mul]
  · show S.residueEval (a + b) = 0
    rw [hS.residueEval_add a ha.1 b hb.1, show S.residueEval a = 0 from hPa, show S.residueEval b = 0 from hPb, add_zero]
  · intro f hf a₀ hf0 hf1
    obtain ⟨instO, hmO⟩ := hS.strictHenselization_henselian
    set F := f.map (algebraMap (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) E) with hFdef
    let ι : Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1 →+* S.strictHenselization := (Subalgebra.inclusion (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra_le_strictHensel hS h1)).toRingHom
    set pO := f.map ι with hpOdef
    have hpO : pO.map (algebraMap S.strictHenselization E) = F := by
      rw [hpOdef, hFdef, Polynomial.map_map]; rfl
    have hF : ∀ i, F.coeff i ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := fun i => by rw [hFdef, coeff_map]; exact (f.coeff i).2
    have h0 : pO.eval (ι a₀) ∈ IsLocalRing.maximalIdeal S.strictHenselization := by
      refine (hmO _).2 ?_
      rw [Curves.LocalToGlobal.eval_lift_subalgebra_coe S.strictHenselization pO F hpO, hFdef]
      show S.residueEval ((f.map (algebraMap (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) E)).eval (a₀ : E)) = 0
      rw [← Curves.LocalToGlobal.eval_lift_subalgebra_coe (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) f _ rfl]; exact hf0
    have hd1 : S.residueEval (F.derivative.eval (a₀ : E)) ≠ 0 := by
      rw [← Curves.LocalToGlobal.derivative_eval_map_subalgebra (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) f F hFdef.symm a₀]; exact hf1
    have h1' : IsUnit (pO.derivative.eval (ι a₀)) := by
      refine (Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt ⟨instO, hmO⟩ _).2 ?_
      rw [Curves.LocalToGlobal.derivative_eval_map_subalgebra S.strictHenselization pO F hpO]; exact hd1
    obtain ⟨aO, haO, haO0⟩ := HenselianLocalRing.is_henselian pO (hf.map ι) (ι a₀) h0 h1'
    have hevsub : S.residueEval ((aO : E) - (a₀ : E)) = 0 := (hmO _).1 haO0
    have hevO : S.residueEval (aO : E) = S.residueEval (a₀ : E) := by
      rw [Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS aO.2 a₀.2.1] at hevsub; exact sub_eq_zero.1 hevsub
    have hroot : F.eval (aO : E) = 0 := (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra S.strictHenselization pO F hpO aO).1 haO
    have hd : S.residueEval (F.derivative.eval (aO : E)) ≠ 0 := by
      have e1 := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS pO.derivative aO
      have e2 := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS pO.derivative (ι a₀)
      rw [← derivative_map, hpO] at e1 e2
      rw [e1, hevO]
      have : S.residueEval ((ι a₀ : S.strictHenselization) : E) = S.residueEval (a₀ : E) := rfl
      rw [← this, ← e2]; exact hd1
    have haR : (aO : E) ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_hensel_root hS h1 hF aO.2 hroot hd
    refine ⟨⟨aO, haR⟩, (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) f F hFdef.symm _).2 hroot, hevsub⟩

theorem _root_.Foliation.Curves.LocalToGlobal.strictHensel_le_infinitelyCloseToFTaSubalgebra : S.strictHenselization ≤ Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1 := by
  have hSR : Algebra.adjoin k S.coefficientFieldAndParams ≤ Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1 := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨i, rfl⟩)
    · exact Curves.LocalToGlobal.mem_infinitelyCloseToFTa_of_mem_liftFieldAlgClosure hS h1 hx
    · exact Curves.LocalToGlobal.param_mem_infinitelyCloseToFTa hS h1 i
  have hRO := Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra_le_strictHensel hS h1
  obtain ⟨instR, hmR⟩ := Curves.LocalToGlobal.isHenselianLocalAt_infinitelyCloseToFTaSubalgebra hS h1
  obtain ⟨hle, ⟨instO, hmO⟩, huniv⟩ := h1.2.2.2.2.2.2.2
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := huniv (Curves.LocalToGlobal.infinitelyCloseToFTaSubalgebra hS h1) (Subalgebra.inclusion hSR)
    (fun s => ⟨fun hs => (hmR _).2 hs, fun hs => (Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt ⟨instR, hmR⟩ _).2 hs⟩)
  obtain ⟨χ, -, hχ⟩ := huniv S.strictHenselization (Subalgebra.inclusion hle)
    (fun s => ⟨fun hs => (hmO _).2 hs, fun hs => (Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt ⟨instO, hmO⟩ _).2 hs⟩)
  have e1 := hχ (AlgHom.id k S.strictHenselization) ⟨fun h hh => (hmO h).2 hh, fun s h hsh => Subtype.ext hsh.symm⟩
  have e2 := hχ ((Subalgebra.inclusion hRO).comp ψ)
    ⟨fun h hh => (hmO _).2 ((hmR _).1 (hψ1 h hh)), fun s h hsh => by
      apply Subtype.ext
      have := congrArg Subtype.val (hψ2 s h hsh)
      exact this⟩
  intro x hx
  have := congrArg (fun f : S.strictHenselization →ₐ[k] S.strictHenselization => ((f ⟨x, hx⟩ : S.strictHenselization) : E)) (e2.trans e1.symm)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  exact (ψ ⟨x, hx⟩).2

end

theorem _root_.Foliation.Curves.LocalToGlobal.memScaledHenselizationForLargeExponents_of_coefficientFieldLifts_of_valuationRingPreimageHenselian (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (h2 : Curves.LocalToGlobal.ValuationRingPreimageHenselian S) : Curves.LocalToGlobal.MemScaledHenselizationForLargeExponents S := by
  intro h hh hw
  have hR : h ∈ Curves.LocalToGlobal.infinitelyCloseToFTa S := Curves.LocalToGlobal.strictHensel_le_infinitelyCloseToFTaSubalgebra hS h1 hh
  have hn : ‖S.residueEval h‖ ≤ 1 := by
    have := (coe_le_nu_iff' (S.residueEval h) 0).1 (by simpa [Curves.LocalToGlobal.StrictHenselianSetting.residueValuation] using hw)
    simpa using this
  have hc := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem h hh)
  have hUB : h ∈ Curves.LocalToGlobal.eventuallyInAM S := by
    have : h = S.residueEvalInv (S.residueEval h) + (h - S.residueEvalInv (S.residueEval h)) := by ring
    rw [this]
    exact Curves.LocalToGlobal.add_mem_eventuallyInAM (Curves.LocalToGlobal.mem_eventuallyInAM_of_mem_Ov (Curves.LocalToGlobal.mem_Ov_of_norm_ev_le_one h1 hc.1 (by rw [hc.2]; exact hn) hS)) (Curves.LocalToGlobal.mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 hR.2)
  obtain ⟨M0, hM0, h0, hM⟩ := hUB
  refine ⟨M0, hM0, h0, fun M hMi => ⟨hM M hMi, fun hev => ?_, fun hpos => ?_⟩⟩
  · exact ((h2.2.2.2.2.2.2 M (fun i => (hMi i).1)).2.2.2.1 ⟨h, hM M hMi⟩).2 hev
  · apply Ideal.subset_span
    show ‖S.residueEval h‖ < 1
    have := (coe_lt_nu_iff' (S.residueEval h) 0).1 (by simpa [Curves.LocalToGlobal.StrictHenselianSetting.residueValuation] using hpos)
    simpa using this

end Foliation.CodimOne.CurvesInputs
