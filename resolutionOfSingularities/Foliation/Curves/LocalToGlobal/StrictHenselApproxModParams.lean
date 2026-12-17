import Foliation.Curves.LocalToGlobal.StrictHenselApproximation
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.strictHensel_le_of_isHenselianLocalAt_of_adjoin_le (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) (R : Subalgebra k E) (hSR : Algebra.adjoin k S.coefficientFieldAndParams ≤ R)
    (hRO : R ≤ S.strictHenselization) (hR : Curves.LocalToGlobal.IsHenselianLocalAt R S.residueEvalKernel) : S.strictHenselization ≤ R := by
  obtain ⟨instR, hmR⟩ := hR
  obtain ⟨hle, ⟨instO, hmO⟩, huniv⟩ := h1.2.2.2.2.2.2.2
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := huniv R (Subalgebra.inclusion hSR)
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

def _root_.Foliation.Curves.LocalToGlobal.paramIdealSet (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E := {z | ∃ g : Fin S.dim → E, (∀ i, g i ∈ S.strictHenselization) ∧ z = ∑ i, S.regularParams i * g i}

theorem _root_.Foliation.Curves.LocalToGlobal.zero_mem_paramIdealSet : (0 : E) ∈ Curves.LocalToGlobal.paramIdealSet S := ⟨0, fun _ => S.strictHenselization.zero_mem, by simp⟩

theorem _root_.Foliation.Curves.LocalToGlobal.add_mem_paramIdealSet {a b : E} (ha : a ∈ Curves.LocalToGlobal.paramIdealSet S) (hb : b ∈ Curves.LocalToGlobal.paramIdealSet S) : a + b ∈ Curves.LocalToGlobal.paramIdealSet S := by
  obtain ⟨g, hg, rfl⟩ := ha; obtain ⟨g', hg', rfl⟩ := hb
  exact ⟨g + g', fun i => S.strictHenselization.add_mem (hg i) (hg' i), by simp [mul_add, Finset.sum_add_distrib]⟩

theorem _root_.Foliation.Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet {a u : E} (ha : a ∈ Curves.LocalToGlobal.paramIdealSet S) (hu : u ∈ S.strictHenselization) : a * u ∈ Curves.LocalToGlobal.paramIdealSet S := by
  obtain ⟨g, hg, rfl⟩ := ha
  exact ⟨fun i => g i * u, fun i => S.strictHenselization.mul_mem (hg i) hu, by rw [Finset.sum_mul]; simp [mul_assoc]⟩

theorem _root_.Foliation.Curves.LocalToGlobal.neg_mem_paramIdealSet {a : E} (ha : a ∈ Curves.LocalToGlobal.paramIdealSet S) : -a ∈ Curves.LocalToGlobal.paramIdealSet S := by
  have := Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet ha (S.strictHenselization.neg_mem S.strictHenselization.one_mem); simpa using this

theorem _root_.Foliation.Curves.LocalToGlobal.param_mem_paramIdealSet (i : Fin S.dim) : S.regularParams i ∈ Curves.LocalToGlobal.paramIdealSet S := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp [S.strictHenselization.one_mem]
    · simp [h, S.strictHenselization.zero_mem]
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp

theorem _root_.Foliation.Curves.LocalToGlobal.mem_strictHensel_of_mem_paramIdealSet (hS : S.IsStandard) {a : E} (ha : a ∈ Curves.LocalToGlobal.paramIdealSet S) : a ∈ S.strictHenselization := by
  obtain ⟨g, hg, rfl⟩ := ha
  exact S.strictHenselization.sum_mem (fun i _ => S.strictHenselization.mul_mem (Curves.LocalToGlobal.param_mem_strictHensel hS i) (hg i))

def _root_.Foliation.Curves.LocalToGlobal.closeToFTaModParams (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) : Set E := {h | h ∈ S.strictHenselization ∧ h - S.residueEvalInv (S.residueEval h) ∈ Curves.LocalToGlobal.paramIdealSet S}

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_closeToFTaModParams_of_mem_liftFieldAlgClosure {c : E} (hc : c ∈ S.liftFieldAlgClosure) : c ∈ Curves.LocalToGlobal.closeToFTaModParams S := ⟨hc.1, by rw [Curves.LocalToGlobal.up_ev_of_mem_liftFieldAlgClosure h1 hS hc, sub_self]; exact Curves.LocalToGlobal.zero_mem_paramIdealSet⟩

theorem _root_.Foliation.Curves.LocalToGlobal.param_mem_closeToFTaModParams (i : Fin S.dim) : S.regularParams i ∈ Curves.LocalToGlobal.closeToFTaModParams S :=
  ⟨Curves.LocalToGlobal.param_mem_strictHensel hS i, by rw [Curves.LocalToGlobal.ev_param_eq_zero hS, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, sub_zero]; exact Curves.LocalToGlobal.param_mem_paramIdealSet i⟩

theorem _root_.Foliation.Curves.LocalToGlobal.add_mem_closeToFTaModParams {a b : E} (ha : a ∈ Curves.LocalToGlobal.closeToFTaModParams S) (hb : b ∈ Curves.LocalToGlobal.closeToFTaModParams S) : a + b ∈ Curves.LocalToGlobal.closeToFTaModParams S := by
  refine ⟨S.strictHenselization.add_mem ha.1 hb.1, ?_⟩
  rw [hS.residueEval_add a ha.1 b hb.1, Curves.LocalToGlobal.up_add_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a + b - (S.residueEvalInv (S.residueEval a) + S.residueEvalInv (S.residueEval b)) = (a - S.residueEvalInv (S.residueEval a)) + (b - S.residueEvalInv (S.residueEval b)) := by ring
  rw [this]; exact Curves.LocalToGlobal.add_mem_paramIdealSet ha.2 hb.2

theorem _root_.Foliation.Curves.LocalToGlobal.mul_mem_closeToFTaModParams {a b : E} (ha : a ∈ Curves.LocalToGlobal.closeToFTaModParams S) (hb : b ∈ Curves.LocalToGlobal.closeToFTaModParams S) : a * b ∈ Curves.LocalToGlobal.closeToFTaModParams S := by
  refine ⟨S.strictHenselization.mul_mem ha.1 hb.1, ?_⟩
  have hca := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha.1)
  rw [hS.residueEval_mul a ha.1 b hb.1, Curves.LocalToGlobal.up_mul_of_mem_Ka h1 hS (hS.residueEval_mem a ha.1) (hS.residueEval_mem b hb.1)]
  have : a * b - S.residueEvalInv (S.residueEval a) * S.residueEvalInv (S.residueEval b) =
      (a - S.residueEvalInv (S.residueEval a)) * b + (b - S.residueEvalInv (S.residueEval b)) * S.residueEvalInv (S.residueEval a) := by ring
  rw [this]; exact Curves.LocalToGlobal.add_mem_paramIdealSet (Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet ha.2 hb.1) (Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet hb.2 hca.1.1)

def _root_.Foliation.Curves.LocalToGlobal.closeToFTaModParamsSubalgebra : Subalgebra k E where
  carrier := Curves.LocalToGlobal.closeToFTaModParams S
  mul_mem' ha hb := Curves.LocalToGlobal.mul_mem_closeToFTaModParams hS h1 ha hb
  add_mem' ha hb := Curves.LocalToGlobal.add_mem_closeToFTaModParams hS h1 ha hb
  algebraMap_mem' c := Curves.LocalToGlobal.mem_closeToFTaModParams_of_mem_liftFieldAlgClosure hS h1 (Curves.LocalToGlobal.algebraMap_mem_liftFieldAlgClosure h1 c)

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_closeToFTaModParams {h : E} (hh : h ∈ Curves.LocalToGlobal.closeToFTaModParams S) (hne : S.residueEval h ≠ 0) : h⁻¹ ∈ Curves.LocalToGlobal.closeToFTaModParams S := by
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
  have hid : h⁻¹ - c⁻¹ = (h - c) * (-(c⁻¹ * h⁻¹)) := by field_simp; ring
  rw [hid]
  exact Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet hh.2 (S.strictHenselization.neg_mem (S.strictHenselization.mul_mem (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hc.1).1 hinvO))

theorem _root_.Foliation.Curves.LocalToGlobal.mem_closeToFTaModParams_of_hensel_root {F : E[X]} (hF : ∀ i, F.coeff i ∈ Curves.LocalToGlobal.closeToFTaModParams S) {a : E} (ha : a ∈ S.strictHenselization)
    (hroot : F.eval a = 0) (hd : S.residueEval (F.derivative.eval a) ≠ 0) : a ∈ Curves.LocalToGlobal.closeToFTaModParams S := by
  refine ⟨ha, ?_⟩
  obtain ⟨qO, hqO⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem S.strictHenselization F (fun i => (hF i).1)
  obtain ⟨qR, hqR⟩ := Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) F hF
  have hc := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha)
  set c := S.residueEvalInv (S.residueEval a) with hcdef
  have hcR : c ∈ Curves.LocalToGlobal.closeToFTaModParams S := Curves.LocalToGlobal.mem_closeToFTaModParams_of_mem_liftFieldAlgClosure hS h1 hc.1
  have hevF : ∀ y ∈ S.strictHenselization, S.residueEval (F.eval y) = (qO.map (Curves.LocalToGlobal.evRingHom hS)).eval (S.residueEval y) := fun y hy => by
    have := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS qO ⟨y, hy⟩; rwa [hqO] at this
  have hevF' : ∀ y ∈ S.strictHenselization, S.residueEval (F.derivative.eval y) =
      (qO.derivative.map (Curves.LocalToGlobal.evRingHom hS)).eval (S.residueEval y) := fun y hy => by
    have := Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom hS qO.derivative ⟨y, hy⟩; rwa [← derivative_map, hqO] at this

  set cO : S.strictHenselization := ⟨c, hc.1.1⟩
  set bO : S.strictHenselization := ⟨a - c, S.strictHenselization.sub_mem ha hc.1.1⟩
  set G := taylor cO qO with hGdef
  obtain ⟨kk, hk⟩ := binomExpansion G 0 bO
  have hGb : ((G.eval (0 + bO) : S.strictHenselization) : E) = 0 := by
    rw [zero_add, hGdef, taylor_eval, Curves.LocalToGlobal.eval_lift_subalgebra_coe S.strictHenselization qO F hqO]
    show F.eval (a - c + c) = 0
    rw [sub_add_cancel, hroot]
  have hG0 : ((G.eval 0 : S.strictHenselization) : E) = F.eval c := by
    rw [hGdef, taylor_eval, zero_add, Curves.LocalToGlobal.eval_lift_subalgebra_coe S.strictHenselization qO F hqO]
  have hG1 : ((G.derivative.eval 0 : S.strictHenselization) : E) = F.derivative.eval c := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hGdef, taylor_coeff_one]
    simp only [zero_add, Nat.cast_zero, mul_one]
    exact Curves.LocalToGlobal.derivative_eval_map_subalgebra S.strictHenselization qO F hqO cO
  have hkE := congrArg Subtype.val hk
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow] at hkE
  rw [hGb, hG0, hG1] at hkE
  have hbv : ((bO : S.strictHenselization) : E) = a - c := rfl
  rw [hbv] at hkE
  have hkO : (kk : E) ∈ S.strictHenselization := kk.2
  set u := F.derivative.eval c + (kk : E) * (a - c) with hudef
  have hbO := S.strictHenselization.sub_mem ha hc.1.1
  have hd' : S.residueEval (F.derivative.eval c) ≠ 0 := by rw [hevF' c hc.1.1, hc.2, ← hevF' a ha]; exact hd
  have hg1O : F.derivative.eval c ∈ S.strictHenselization := by rw [← hG1]; exact (G.derivative.eval 0).2
  have huO : u ∈ S.strictHenselization := S.strictHenselization.add_mem hg1O (S.strictHenselization.mul_mem hkO hbO)
  have hbev : S.residueEval (a - c) = 0 := by rw [Curves.LocalToGlobal.ev_sub_of_mem_strictHensel hS ha hc.1.1, hc.2, sub_self]
  have huev : S.residueEval u ≠ 0 := by
    rw [hudef, hS.residueEval_add _ hg1O _ (S.strictHenselization.mul_mem hkO hbO), hS.residueEval_mul _ hkO _ hbO, hbev, mul_zero, add_zero]
    exact hd'
  have hu0 : u ≠ 0 := by intro h0; rw [h0, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at huev; exact huev rfl
  have hmul : (a - c) * u = -(F.eval c) := by
    rw [hudef]; linear_combination -hkE
  have hbexp : a - c = F.eval c * (-u⁻¹) := by
    rw [mul_neg, ← neg_mul, ← hmul, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  have hg0R : F.eval c ∈ Curves.LocalToGlobal.closeToFTaModParams S := by
    have := (qR.eval (⟨c, hcR⟩ : Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1)).2
    rwa [Curves.LocalToGlobal.eval_lift_subalgebra_coe (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) qR F hqR] at this
  have hg0ev : S.residueEval (F.eval c) = 0 := by rw [hevF c hc.1.1, hc.2, ← hevF a ha, hroot, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS]
  have hg0I : F.eval c ∈ Curves.LocalToGlobal.paramIdealSet S := by
    have := hg0R.2; rwa [hg0ev, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, sub_zero] at this
  rw [hbexp]
  exact Curves.LocalToGlobal.mul_strictHensel_mem_paramIdealSet hg0I (S.strictHenselization.neg_mem (Curves.LocalToGlobal.inv_mem_strictHensel_of_ev_ne_zero hS huO huev))

end

section

variable (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS h1

theorem _root_.Foliation.Curves.LocalToGlobal.isHenselianLocalAt_closeToFTaModParamsSubalgebra : Curves.LocalToGlobal.IsHenselianLocalAt (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) S.residueEvalKernel := by
  refine Curves.LocalToGlobal.isHenselianLocalAt_of_inv_mem_of_hensel (show S.residueEval 0 = 0 from Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS)
    (show ¬ S.residueEval 1 = 0 by rw [Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS]; exact one_ne_zero)
    (fun g hg hP => Curves.LocalToGlobal.inv_mem_closeToFTaModParams hS h1 hg hP) (fun a ha b hb hP => ?_) (fun a ha b hb hPa hPb => ?_) ?_
  · show S.residueEval (a * b) = 0
    rw [hS.residueEval_mul a ha.1 b hb.1, show S.residueEval a = 0 from hP, zero_mul]
  · show S.residueEval (a + b) = 0
    rw [hS.residueEval_add a ha.1 b hb.1, show S.residueEval a = 0 from hPa, show S.residueEval b = 0 from hPb, add_zero]
  · intro f hf a₀ hf0 hf1
    obtain ⟨instO, hmO⟩ := hS.strictHenselization_henselian
    set F := f.map (algebraMap (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) E) with hFdef
    let ι : Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1 →+* S.strictHenselization := (Subalgebra.inclusion (fun _ (h : _ ∈ Curves.LocalToGlobal.closeToFTaModParams S) => h.1)).toRingHom
    set pO := f.map ι with hpOdef
    have hpO : pO.map (algebraMap S.strictHenselization E) = F := by
      rw [hpOdef, hFdef, Polynomial.map_map]; rfl
    have hF : ∀ i, F.coeff i ∈ Curves.LocalToGlobal.closeToFTaModParams S := fun i => by rw [hFdef, coeff_map]; exact (f.coeff i).2
    have h0 : pO.eval (ι a₀) ∈ IsLocalRing.maximalIdeal S.strictHenselization := by
      refine (hmO _).2 ?_
      rw [Curves.LocalToGlobal.eval_lift_subalgebra_coe S.strictHenselization pO F hpO, hFdef]
      show S.residueEval ((f.map (algebraMap (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) E)).eval (a₀ : E)) = 0
      rw [← Curves.LocalToGlobal.eval_lift_subalgebra_coe (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) f _ rfl]; exact hf0
    have hd1 : S.residueEval (F.derivative.eval (a₀ : E)) ≠ 0 := by
      rw [← Curves.LocalToGlobal.derivative_eval_map_subalgebra (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) f F hFdef.symm a₀]; exact hf1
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
    have haR : (aO : E) ∈ Curves.LocalToGlobal.closeToFTaModParams S := Curves.LocalToGlobal.mem_closeToFTaModParams_of_hensel_root hS h1 hF aO.2 hroot hd
    exact ⟨⟨aO, haR⟩, (Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1) f F hFdef.symm _).2 hroot, hevsub⟩

theorem _root_.Foliation.Curves.LocalToGlobal.mem_paramIdealSet_of_ev_eq_zero {h : E} (hh : h ∈ S.strictHenselization) (hev : S.residueEval h = 0) : h ∈ Curves.LocalToGlobal.paramIdealSet S := by
  have hR : h ∈ Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1 := Curves.LocalToGlobal.strictHensel_le_of_isHenselianLocalAt_of_adjoin_le h1 (Curves.LocalToGlobal.closeToFTaModParamsSubalgebra hS h1)
    (Algebra.adjoin_le (by rintro x (hx | ⟨i, rfl⟩); exacts [Curves.LocalToGlobal.mem_closeToFTaModParams_of_mem_liftFieldAlgClosure hS h1 hx, Curves.LocalToGlobal.param_mem_closeToFTaModParams hS h1 i]))
    (fun _ h => h.1) (Curves.LocalToGlobal.isHenselianLocalAt_closeToFTaModParamsSubalgebra hS h1) hh
  have := hR.2; rwa [hev, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, sub_zero] at this

end

theorem _root_.Foliation.Curves.LocalToGlobal.memScaledHenselizationForLargeExponents_of_coefficientFieldLifts (hS : S.IsStandard) (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S) : Curves.LocalToGlobal.MemScaledHenselizationForLargeExponents S := by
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
  have hPw : 0 < S.residueValuation h → ‖S.residueEval h‖ < 1 := fun hpos => by
    have := (coe_lt_nu_iff' (S.residueEval h) 0).1 (by simpa [Curves.LocalToGlobal.StrictHenselianSetting.residueValuation] using hpos)
    simpa using this
  obtain ⟨M0, hM0, h0, hM⟩ := hUB
  by_cases hev : S.residueEval h = 0
  swap
  · exact ⟨M0, hM0, h0, fun M hMi => ⟨hM M hMi, fun h' => absurd h' hev,
      fun hpos => Ideal.subset_span (hPw hpos)⟩⟩
  obtain ⟨g, hg, hgs⟩ := Curves.LocalToGlobal.mem_paramIdealSet_of_ev_eq_zero hS h1 hh hev
  obtain ⟨L, hL, hL0, hLb⟩ := Curves.LocalToGlobal.exists_divisibleValueGroup_exp_neg_mul_lt_one hS (∑ i, ‖S.residueEval (g i)‖)
  have hXg : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)), S.liftedMonomial L * g i ∈ Curves.LocalToGlobal.eventuallyInAM S := by
    intro i _
    refine Curves.LocalToGlobal.X_mul_mem_eventuallyInAM_of_isInfinitelyXDivisible hS h1 (hg i) (Curves.LocalToGlobal.strictHensel_le_infinitelyCloseToFTaSubalgebra hS h1 (hg i)).2 hL ?_
    have hle : ‖S.residueEval (g i)‖ ≤ ∑ i, ‖S.residueEval (g i)‖ :=
      Finset.single_le_sum (f := fun i => ‖S.residueEval (g i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hLb.le
  obtain ⟨M1, hM1, hM10, hM1m⟩ := Curves.LocalToGlobal.exists_bound_eventuallyInAM_finset Finset.univ (fun i => S.liftedMonomial L * g i) hXg
  have hmax : ∀ a b : ℝ, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → max a b ∈ divisibleValueGroup S.residueField := fun a b ha hb => by
    rcases max_choice a b with h' | h' <;> rw [h'] <;> assumption
  refine ⟨max M0 (max M1 L), hmax _ _ hM0 (hmax _ _ hM1 hL), le_max_of_le_left h0, fun M hMi => ?_⟩
  have hMi0 : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i := fun i => ⟨(hMi i).1, le_trans (le_max_left _ _) (hMi i).2⟩
  have hMi1 : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M1 ≤ M i := fun i =>
    ⟨(hMi i).1, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hMi i).2⟩
  have hMiL : ∀ i, L ≤ M i := fun i => le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hMi i).2
  refine ⟨hM M hMi0, fun _ => ?_, fun hpos => Ideal.subset_span (hPw hpos)⟩
  have hsub : ∀ i, M i - L ∈ divisibleValueGroup S.residueField := fun i => (divisibleValueGroup S.residueField).sub_mem (hMi i).1 hL
  have htA : ∀ i, S.liftedMonomial (M i) * g i ∈ S.valuationRingScaledHenselization M := by
    intro i
    have : S.liftedMonomial (M i) * g i = S.liftedMonomial (M i - L) * (S.liftedMonomial L * g i) := by
      rw [← mul_assoc, ← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS (hsub i) hL, sub_add_cancel]
    rw [this]
    exact (S.valuationRingScaledHenselization M).mul_mem (Curves.LocalToGlobal.subset_henselizationIn (Or.inl (Curves.LocalToGlobal.X_mem_Ov_of_nonneg h1 hS (hsub i) (by linarith [hMiL i]))))
      (hM1m M hMi1 i (Finset.mem_univ i))
  have hωA : ∀ i, S.scaledParam M i ∈ S.valuationRingScaledHenselization M := fun i => Curves.LocalToGlobal.subset_henselizationIn (Or.inr ⟨i, rfl⟩)
  have heq : (⟨h, hM M hMi0⟩ : S.valuationRingScaledHenselization M) = ∑ i, (⟨S.scaledParam M i, hωA i⟩ : S.valuationRingScaledHenselization M) * ⟨S.liftedMonomial (M i) * g i, htA i⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    show h = ∑ i, S.scaledParam M i * (S.liftedMonomial (M i) * g i)
    rw [hgs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hX0 := Curves.LocalToGlobal.X_ne_zero_of_mem_divisibleValueGroup h1 hS (hMi i).1
    unfold Curves.LocalToGlobal.StrictHenselianSetting.scaledParam
    field_simp
  rw [heq]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))

end Foliation.CodimOne.CurvesInputs
