import Foliation.Curves.LocalToGlobal.SettingBasicFacts
import Foliation.Algebra.HenselNonMonic
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section Generic

theorem _root_.Foliation.Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt {H : Subalgebra k E} {P : Set E} (hH : Curves.LocalToGlobal.IsHenselianLocalAt H P) (h : H) :
    IsUnit h ↔ (h : E) ∉ P := by
  obtain ⟨inst, hm⟩ := hH
  have : IsLocalRing H := inst.toIsLocalRing
  rw [← hm h, IsLocalRing.mem_maximalIdeal]
  exact ⟨fun hu hn => hn hu, fun hn => by by_contra hu; exact hn hu⟩

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_of_isHenselianLocalAt {H : Subalgebra k E} {P : Set E} (hH : Curves.LocalToGlobal.IsHenselianLocalAt H P) {g : E} (hg : g ∈ H)
    (hP : g ∉ P) : g⁻¹ ∈ H := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ((Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt hH ⟨g, hg⟩).2 hP)
  have h1 : g * (b : E) = 1 := congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

theorem _root_.Foliation.Curves.LocalToGlobal.isHenselianLocalAt_of_inv_mem_of_hensel {H : Subalgebra k E} {P : Set E} (h0 : (0 : E) ∈ P) (h1 : (1 : E) ∉ P)
    (hinv : ∀ g ∈ H, g ∉ P → g⁻¹ ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a ∈ P → a * b ∈ P)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a ∈ P → b ∈ P → a + b ∈ P)
    (hhens : ∀ f : H[X], f.Monic → ∀ a₀ : H, ((f.eval a₀ : H) : E) ∈ P →
      ((f.derivative.eval a₀ : H) : E) ∉ P → ∃ a : H, f.IsRoot a ∧ (a : E) - a₀ ∈ P) :
    Curves.LocalToGlobal.IsHenselianLocalAt H P := by
  have hu : ∀ h : H, IsUnit h ↔ (h : E) ∉ P := by
    intro h
    constructor
    · rintro ⟨u, rfl⟩ hP
      have hm := hmul _ u.1.2 _ (u⁻¹ : Hˣ).1.2 hP
      have : ((u : H) : E) * (((u⁻¹ : Hˣ) : H) : E) = 1 := congrArg Subtype.val u.mul_inv
      rw [this] at hm
      exact h1 hm
    · intro hP
      have hne : (h : E) ≠ 0 := fun h' => hP (h' ▸ h0)
      exact isUnit_iff_exists_inv.2 ⟨⟨(h : E)⁻¹, hinv _ h.2 hP⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
  have hloc : IsLocalRing H := by
    refine IsLocalRing.of_nonunits_add (fun a b ha hb => ?_)
    have ha' : (a : E) ∈ P := by by_contra h; exact ha ((hu a).2 h)
    have hb' : (b : E) ∈ P := by by_contra h; exact hb ((hu b).2 h)
    intro hab
    exact ((hu (a + b)).1 hab) (hadd _ a.2 _ b.2 ha' hb')
  have hmax : ∀ h : H, h ∈ IsLocalRing.maximalIdeal H ↔ (h : E) ∈ P := by
    intro h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu, not_not]
  refine ⟨⟨fun f hf a₀ hf0 hf1 => ?_⟩, hmax⟩
  have hP0 : ((f.eval a₀ : H) : E) ∈ P := (hmax _).1 hf0
  have hP1 : ((f.derivative.eval a₀ : H) : E) ∉ P := (hu _).1 hf1
  obtain ⟨a, ha, haP⟩ := hhens f hf a₀ hP0 hP1
  exact ⟨a, ha, (hmax _).2 haP⟩

theorem _root_.Foliation.Curves.LocalToGlobal.hensel_root_unique_of_norm_lt_one {T : Type*} [CommRing T] [IsDomain T] (φ : T →+* Ω) (hφ : ∀ t, ‖φ t‖ ≤ 1)
    (p : T[X]) (a₀ y y' : T) (hy : p.IsRoot y) (hy' : p.IsRoot y') (h1 : ‖φ (y - a₀)‖ < 1)
    (h2 : ‖φ (y' - a₀)‖ < 1) (hd : ‖φ (p.derivative.eval a₀)‖ = 1) : y = y' := by
  obtain ⟨c, hc⟩ := binomExpansion p y' (y - y')
  have hyy : y' + (y - y') = y := by ring
  rw [hyy, hy.eq_zero, hy'.eq_zero] at hc
  have hfac : (y - y') * (p.derivative.eval y' + c * (y - y')) = 0 := by
    linear_combination -hc
  have hδ : ‖φ (y - y')‖ < 1 := by
    have : y - y' = (y - a₀) - (y' - a₀) := by ring
    rw [this, _root_.map_sub, sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [norm_neg]
    exact max_lt h1 h2
  obtain ⟨m, hm⟩ := sub_dvd_eval_sub y' a₀ p.derivative
  have hm' : ‖φ (p.derivative.eval y' - p.derivative.eval a₀)‖ < 1 := by
    rw [hm, _root_.map_mul, norm_mul]
    calc ‖φ (y' - a₀)‖ * ‖φ m‖ ≤ ‖φ (y' - a₀)‖ * 1 := mul_le_mul_of_nonneg_left (hφ m) (norm_nonneg _)
      _ < 1 := by rwa [mul_one]
  have hsmall : ‖φ ((p.derivative.eval y' - p.derivative.eval a₀) + c * (y - y'))‖ < 1 := by
    rw [_root_.map_add]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hm' ?_)
    rw [_root_.map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hφ c)) hδ
  have hne : p.derivative.eval y' + c * (y - y') ≠ 0 := by
    intro h0
    have heq : p.derivative.eval y' + c * (y - y') =
        p.derivative.eval a₀ + ((p.derivative.eval y' - p.derivative.eval a₀) + c * (y - y')) := by ring
    have hn : ‖φ (p.derivative.eval y' + c * (y - y'))‖ = 1 := by
      rw [heq, _root_.map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hd]; exact (ne_of_lt hsmall).symm), hd]
      exact max_eq_left hsmall.le
    rw [h0, _root_.map_zero, norm_zero] at hn
    exact zero_ne_one hn
  have := (mul_eq_zero.1 hfac).resolve_right hne
  exact sub_eq_zero.1 this

theorem _root_.Foliation.Curves.LocalToGlobal.exists_polynomial_lift_of_coeff_mem (T : Subalgebra k E) (p : E[X]) (hp : ∀ i, p.coeff i ∈ T) :
    ∃ q : T[X], q.map (algebraMap T E) = p := by
  have : p ∈ Polynomial.lifts (algebraMap T E) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 (fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  exact (Polynomial.mem_lifts p).1 this

theorem _root_.Foliation.Curves.LocalToGlobal.eval_map_subalgebra_coe (T : Subalgebra k E) (q : T[X]) (y : T) :
    (q.map (algebraMap T E)).eval (y : E) = ((q.eval y : T) : E) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap T E) y

theorem _root_.Foliation.Curves.LocalToGlobal.mem_henselizationIn {O : Subalgebra k E} {P C : Set E} {x : E} :
    x ∈ Curves.LocalToGlobal.henselizationIn O P C ↔ ∀ H : Subalgebra k E, H ≤ O → C ⊆ H → Curves.LocalToGlobal.IsHenselianLocalAt H P → x ∈ H := by
  unfold Curves.LocalToGlobal.henselizationIn
  rw [Algebra.mem_sInf]
  exact ⟨fun h H h1 h2 h3 => h H ⟨h1, h2, h3⟩, fun h H hH => h H hH.1 hH.2.1 hH.2.2⟩

theorem _root_.Foliation.Curves.LocalToGlobal.subset_henselizationIn {O : Subalgebra k E} {P C : Set E} : C ⊆ Curves.LocalToGlobal.henselizationIn O P C :=
  fun _ hx => Curves.LocalToGlobal.mem_henselizationIn.2 (fun _ _ hC _ => hC hx)

end Generic

section Setting

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.Curves.LocalToGlobal.evRingHom (hS : S.IsStandard) : S.strictHenselization →+* Ω where
  toFun h := S.residueEval h
  map_one' := Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS
  map_mul' a b := hS.residueEval_mul a a.2 b b.2
  map_zero' := Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS
  map_add' a b := hS.residueEval_add a a.2 b b.2

theorem _root_.Foliation.Curves.LocalToGlobal.evRingHom_apply (hS : S.IsStandard) (h : S.strictHenselization) : Curves.LocalToGlobal.evRingHom hS h = S.residueEval h := rfl

theorem _root_.Foliation.Curves.LocalToGlobal.ev_sub_of_mem_strictHensel (hS : S.IsStandard) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b :=
  (Curves.LocalToGlobal.evRingHom hS).map_sub ⟨a, ha⟩ ⟨b, hb⟩

theorem _root_.Foliation.Curves.LocalToGlobal.ev_neg_of_mem_strictHensel (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) : S.residueEval (-a) = -S.residueEval a :=
  (Curves.LocalToGlobal.evRingHom hS).map_neg ⟨a, ha⟩

theorem _root_.Foliation.Curves.LocalToGlobal.ev_inv_of_mem_strictHensel (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) (ha' : a⁻¹ ∈ S.strictHenselization) (h0 : a ≠ 0) :
    S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  have : S.residueEval a * S.residueEval a⁻¹ = 1 := by
    rw [← hS.residueEval_mul a ha _ ha', mul_inv_cancel₀ h0]; exact Curves.LocalToGlobal.StrictHenselianSetting.ev_one_of_isStandard hS
  exact eq_inv_of_mul_eq_one_right this

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_strictHensel_of_ev_ne_zero (hS : S.IsStandard) {a : E} (ha : a ∈ S.strictHenselization) (h0 : S.residueEval a ≠ 0) : a⁻¹ ∈ S.strictHenselization :=
  Curves.LocalToGlobal.inv_mem_of_isHenselianLocalAt hS.strictHenselization_henselian ha h0

theorem _root_.Foliation.Curves.LocalToGlobal.ev_param_eq_zero (hS : S.IsStandard) (i : Fin S.dim) : S.residueEval (S.regularParams i) = 0 := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  obtain ⟨hle, hloc, -⟩ := hS.strictHenselization_indEtale
  obtain ⟨hinst, hm⟩ := hS.strictHenselization_henselian
  have hmem : (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) ∈ IsLocalRing.maximalIdeal S.kummerNormalization := by
    rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  have hnu : ¬ IsUnit (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) := (IsLocalRing.mem_maximalIdeal _).1 hmem
  have hnu' : ¬ IsUnit (⟨S.regularParams i, hle (hS.regularParams_mem i)⟩ : S.strictHenselization) := by
    intro hu
    let _ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    exact hnu (hloc.map_nonunit _ hu)
  have : (⟨S.regularParams i, hle (hS.regularParams_mem i)⟩ : S.strictHenselization) ∈ IsLocalRing.maximalIdeal S.strictHenselization :=
    (IsLocalRing.mem_maximalIdeal _).2 hnu'
  exact (hm _).1 this

theorem _root_.Foliation.Curves.LocalToGlobal.param_mem_strictHensel (hS : S.IsStandard) (i : Fin S.dim) : S.regularParams i ∈ S.strictHenselization := hS.kummerNormalization_le (hS.regularParams_mem i)

section FTa

variable (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_strictHensel_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a ∈ S.strictHenselization := ha.1

theorem _root_.Foliation.Curves.LocalToGlobal.add_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1; rw [← hL] at ha hb ⊢; exact L.add_mem ha hb

theorem _root_.Foliation.Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1; rw [← hL] at ha hb ⊢; exact L.mul_mem ha hb

theorem _root_.Foliation.Curves.LocalToGlobal.neg_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : -a ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1; rw [← hL] at ha ⊢; exact L.neg_mem ha

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1; rw [← hL] at ha ⊢; exact L.inv_mem ha

theorem _root_.Foliation.Curves.LocalToGlobal.algebraMap_mem_liftFieldAlgClosure (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := h1.2.2.2.1; rw [← hL]; exact L.algebraMap_mem c

theorem _root_.Foliation.Curves.LocalToGlobal.zero_mem_liftFieldAlgClosure : (0 : E) ∈ S.liftFieldAlgClosure := by simpa using Curves.LocalToGlobal.algebraMap_mem_liftFieldAlgClosure h1 (0 : k)

theorem _root_.Foliation.Curves.LocalToGlobal.one_mem_liftFieldAlgClosure : (1 : E) ∈ S.liftFieldAlgClosure := by simpa using Curves.LocalToGlobal.algebraMap_mem_liftFieldAlgClosure h1 (1 : k)

theorem _root_.Foliation.Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) (h : S.residueEval a = S.residueEval b) : a = b :=
  h1.2.2.2.2.1 a ha b hb h

theorem _root_.Foliation.Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  have hex : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a := by
    obtain ⟨b, hb, he⟩ := h1.2.2.2.2.2.1 a ha; exact ⟨b, hb, he⟩
  unfold Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv; rw [dif_pos hex]; exact hex.choose_spec

theorem _root_.Foliation.Curves.LocalToGlobal.up_ev_of_mem_liftFieldAlgClosure (hS : S.IsStandard) {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval a) = a :=
  Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha.1)).1 ha (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.residueEval_mem a ha.1)).2

theorem _root_.Foliation.Curves.LocalToGlobal.up_zero_of_isStandard (hS : S.IsStandard) : S.residueEvalInv 0 = 0 := by
  have := Curves.LocalToGlobal.up_ev_of_mem_liftFieldAlgClosure h1 hS (Curves.LocalToGlobal.zero_mem_liftFieldAlgClosure h1); rwa [Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at this

theorem _root_.Foliation.Curves.LocalToGlobal.up_add_of_mem_Ka (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  have hab : a + b ∈ algClosureInCompletion S.residueField := (algClosureInCompletion S.residueField).add_mem ha hb
  refine Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hab).1 (Curves.LocalToGlobal.add_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).1) ?_
  rw [(Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hab).2, hS.residueEval_add _ (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).1.1 _ (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).1.1, (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).2,
    (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).2]

theorem _root_.Foliation.Curves.LocalToGlobal.up_mul_of_mem_Ka (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  have hab : a * b ∈ algClosureInCompletion S.residueField := (algClosureInCompletion S.residueField).mul_mem ha hb
  refine Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hab).1 (Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).1) ?_
  rw [(Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hab).2, hS.residueEval_mul _ (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).1.1 _ (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).1.1, (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha).2,
    (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hb).2]

theorem _root_.Foliation.Curves.LocalToGlobal.up_inv_of_mem_Ka (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [inv_zero, Curves.LocalToGlobal.up_zero_of_isStandard h1 hS, inv_zero]
  have hai : a⁻¹ ∈ algClosureInCompletion S.residueField := (algClosureInCompletion S.residueField).inv_mem ha
  have hu := Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 ha
  have hne : S.residueEvalInv a ≠ 0 := by
    intro h; rw [h, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at hu; exact h0 hu.2.symm
  refine Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hai).1 (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hu.1) ?_
  rw [(Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 hai).2, Curves.LocalToGlobal.ev_inv_of_mem_strictHensel hS hu.1.1 (Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure' h1 hu.1).1 hne, hu.2]

theorem _root_.Foliation.Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial γ ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ :=
  Curves.LocalToGlobal.up_mem_liftFieldAlgClosure_and_ev_up_eq h1 (hS.frame_standard.2.valuePow_mem γ hγ)

theorem _root_.Foliation.Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup (hS : S.IsStandard) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b := by
  refine Curves.LocalToGlobal.eq_of_ev_eq_of_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ((divisibleValueGroup S.residueField).add_mem ha hb)).1
    (Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ha).1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hb).1) ?_
  rw [(Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ((divisibleValueGroup S.residueField).add_mem ha hb)).2, hS.residueEval_mul _ (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ha).1.1 _
    (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hb).1.1, (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS ha).2, (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hb).2, hS.frame_standard.2.valuePow_add a ha b hb]

theorem _root_.Foliation.Curves.LocalToGlobal.X_ne_zero_of_mem_divisibleValueGroup (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 := by
  intro h
  have := (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hγ).2
  rw [h, Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS] at this
  exact hS.frame_standard.2.valuePow_ne_zero γ hγ this.symm

theorem _root_.Foliation.Curves.LocalToGlobal.X_zero_eq_one_of_isStandard (hS : S.IsStandard) : S.liftedMonomial 0 = 1 := by
  have hz : (0 : ℝ) ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).zero_mem
  have hx := Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS hz hz
  rw [add_zero] at hx
  have hne := Curves.LocalToGlobal.X_ne_zero_of_mem_divisibleValueGroup h1 hS hz
  have : S.liftedMonomial 0 * S.liftedMonomial 0 = S.liftedMonomial 0 * 1 := by rw [mul_one]; exact hx.symm
  exact mul_left_cancel₀ hne this

theorem _root_.Foliation.Curves.LocalToGlobal.X_neg_mul_X_of_mem_divisibleValueGroup (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) * S.liftedMonomial γ = 1 := by
  rw [← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS ((divisibleValueGroup S.residueField).neg_mem hγ) hγ, neg_add_cancel, Curves.LocalToGlobal.X_zero_eq_one_of_isStandard h1 hS]

theorem _root_.Foliation.Curves.LocalToGlobal.X_neg_eq_inv_of_mem_divisibleValueGroup (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Curves.LocalToGlobal.X_neg_mul_X_of_mem_divisibleValueGroup h1 hS hγ)

end FTa

theorem _root_.Foliation.Curves.LocalToGlobal.norm_xpow_eq_exp_neg_of_mem_divisibleValueGroup (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : ‖S.frame.valuePow γ‖ = Real.exp (-γ) := by
  have hv := hS.frame_standard.2.addValReal_valuePow γ hγ
  have hpos : 0 < ‖S.frame.valuePow γ‖ := norm_pos_iff.2 (hS.frame_standard.2.valuePow_ne_zero γ hγ)
  unfold addValReal at hv
  rw [← Real.exp_log hpos]
  congr 1; linarith

theorem _root_.Foliation.Curves.LocalToGlobal.exists_divisibleValueGroup_nonneg_ge (hS : S.IsStandard) (t : ℝ) : ∃ N ∈ divisibleValueGroup S.residueField, 0 ≤ N ∧ t ≤ N := by
  obtain ⟨a, haK, ha0, ha1⟩ := hS.frame_standard.1.2.2.exists_norm_ne_one
  have hg : addValReal a ∈ divisibleValueGroup S.residueField := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hv0 : addValReal a ≠ 0 := by
    unfold addValReal; intro h
    have : Real.log ‖a‖ = 0 := by linarith
    rcases Real.log_eq_zero.1 this with h' | h' | h'
    · linarith
    · exact ha1 h'
    · linarith
  have hg' : |addValReal a| ∈ divisibleValueGroup S.residueField := by
    rcases abs_choice (addValReal a) with h | h <;> rw [h]
    · exact hg
    · exact (divisibleValueGroup S.residueField).neg_mem hg
  have hgpos : 0 < |addValReal a| := abs_pos.2 hv0
  obtain ⟨n, hn⟩ := exists_nat_ge (t / |addValReal a|)
  refine ⟨n • |addValReal a|, (divisibleValueGroup S.residueField).toAddSubmonoid.nsmul_mem hg' n, by positivity, ?_⟩
  rw [nsmul_eq_mul]
  rw [div_le_iff₀ hgpos] at hn
  exact hn

theorem _root_.Foliation.Curves.LocalToGlobal.exists_divisibleValueGroup_exp_neg_mul_lt_one (hS : S.IsStandard) (C : ℝ) : ∃ N ∈ divisibleValueGroup S.residueField, 0 ≤ N ∧ Real.exp (-N) * C < 1 := by
  obtain ⟨N, hN, h0, hC⟩ := Curves.LocalToGlobal.exists_divisibleValueGroup_nonneg_ge hS C
  refine ⟨N, hN, h0, ?_⟩
  have h1 : Real.exp (-N) * C ≤ Real.exp (-N) * N := mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
  have h2 : Real.exp (-N) * N < Real.exp (-N) * Real.exp N :=
    mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp N]) (Real.exp_pos _)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

section FTa2

variable (h1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include h1

theorem _root_.Foliation.Curves.LocalToGlobal.mem_Ov_of_norm_ev_le_one {a : E} (ha : a ∈ S.liftFieldAlgClosure) (hn : ‖S.residueEval a‖ ≤ 1) (hS : S.IsStandard) : a ∈ S.valuationRingLift :=
  ⟨ha, hS.residueEval_mem a ha.1, hn⟩

theorem _root_.Foliation.Curves.LocalToGlobal.X_mem_Ov_of_nonneg (hS : S.IsStandard) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (h0 : 0 ≤ γ) : S.liftedMonomial γ ∈ S.valuationRingLift := by
  refine Curves.LocalToGlobal.mem_Ov_of_norm_ev_le_one h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hγ).1 ?_ hS
  rw [(Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hγ).2, Curves.LocalToGlobal.norm_xpow_eq_exp_neg_of_mem_divisibleValueGroup hS hγ]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem _root_.Foliation.Curves.LocalToGlobal.exists_X_mul_mem_Ov (hS : S.IsStandard) {c : E} (hc : c ∈ S.liftFieldAlgClosure) :
    ∃ N ∈ divisibleValueGroup S.residueField, 0 ≤ N ∧ S.liftedMonomial N * c ∈ S.valuationRingLift := by
  obtain ⟨N, hN, h0, hlt⟩ := Curves.LocalToGlobal.exists_divisibleValueGroup_exp_neg_mul_lt_one hS ‖S.residueEval c‖
  refine ⟨N, hN, h0, Curves.LocalToGlobal.mem_Ov_of_norm_ev_le_one h1 (Curves.LocalToGlobal.mul_mem_liftFieldAlgClosure h1 (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hN).1 hc) ?_ hS⟩
  rw [hS.residueEval_mul _ (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hN).1.1 _ hc.1, norm_mul, (Curves.LocalToGlobal.X_mem_liftFieldAlgClosure_and_ev_X_eq_xpow h1 hS hN).2, Curves.LocalToGlobal.norm_xpow_eq_exp_neg_of_mem_divisibleValueGroup hS hN]
  exact hlt.le

theorem _root_.Foliation.Curves.LocalToGlobal.X_neg_mul_param_eq_X_mul_omega (hS : S.IsStandard) (M : Fin S.dim → ℝ) (i : Fin S.dim) (hM : M i ∈ divisibleValueGroup S.residueField) {N : ℝ}
    (hN : N ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-N) * S.regularParams i = S.liftedMonomial (M i - N) * S.scaledParam M i := by
  unfold Curves.LocalToGlobal.StrictHenselianSetting.scaledParam
  have hsub : M i - N ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).sub_mem hM hN
  have hX : S.liftedMonomial (M i - N) * (S.liftedMonomial (M i))⁻¹ = S.liftedMonomial (-N) := by
    rw [← Curves.LocalToGlobal.X_neg_eq_inv_of_mem_divisibleValueGroup h1 hS hM, ← Curves.LocalToGlobal.X_add_of_mem_divisibleValueGroup h1 hS hsub ((divisibleValueGroup S.residueField).neg_mem hM)]; congr 1; ring
  rw [← hX]; ring

end FTa2

theorem _root_.Foliation.Curves.LocalToGlobal.norm_ev_le_one_of_isHenselianLocalAt (hS : S.IsStandard) {H : Subalgebra k E} (hO : H ≤ S.strictHenselization) (hH : Curves.LocalToGlobal.IsHenselianLocalAt H S.positiveValuationSet)
    {h : E} (hh : h ∈ H) : ‖S.residueEval h‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hP : h ∉ S.positiveValuationSet := fun hp => by have : ‖S.residueEval h‖ < 1 := hp; linarith
  have hinv := Curves.LocalToGlobal.inv_mem_of_isHenselianLocalAt hH hh hP
  have h0 : h ≠ 0 := by
    rintro rfl; rw [Curves.LocalToGlobal.StrictHenselianSetting.ev_zero_of_isStandard hS, norm_zero] at hlt; linarith
  have hev : S.residueEval h⁻¹ = (S.residueEval h)⁻¹ := Curves.LocalToGlobal.ev_inv_of_mem_strictHensel hS (hO hh) (hO hinv) h0
  have hPi : h⁻¹ ∈ S.positiveValuationSet := by
    show ‖S.residueEval h⁻¹‖ < 1
    rw [hev, norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
  have hu : IsUnit (⟨h⁻¹, hinv⟩ : H) :=
    isUnit_iff_exists_inv.2 ⟨⟨h, hh⟩, Subtype.ext (inv_mul_cancel₀ h0)⟩
  exact (Curves.LocalToGlobal.isUnit_iff_not_mem_of_isHenselianLocalAt hH _).1 hu hPi

theorem _root_.Foliation.Curves.LocalToGlobal.mem_normLeOneSubalgebra_iff {hS : S.IsStandard} {h : E} : h ∈ Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS ↔ h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1 := Iff.rfl

theorem _root_.Foliation.Curves.LocalToGlobal.normLeOneSubalgebra_le_strictHensel (hS : S.IsStandard) : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS ≤ S.strictHenselization := fun _ h => h.1

noncomputable def _root_.Foliation.Curves.LocalToGlobal.evNormBallRingHom (hS : S.IsStandard) : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS →+* Ω :=
  (Curves.LocalToGlobal.evRingHom hS).comp (Subalgebra.inclusion (Curves.LocalToGlobal.normLeOneSubalgebra_le_strictHensel hS)).toRingHom

theorem _root_.Foliation.Curves.LocalToGlobal.evNormBallRingHom_apply (hS : S.IsStandard) (h : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS) : Curves.LocalToGlobal.evNormBallRingHom hS h = S.residueEval h := rfl

theorem _root_.Foliation.Curves.LocalToGlobal.norm_evNormBallRingHom_le_one (hS : S.IsStandard) (h : Curves.LocalToGlobal.StrictHenselianSetting.normLeOneSubalgebra hS) : ‖Curves.LocalToGlobal.evNormBallRingHom hS h‖ ≤ 1 := h.2.2

theorem _root_.Foliation.Curves.LocalToGlobal.ev_eval_map_eq_eval_map_evRingHom (hS : S.IsStandard) (p : S.strictHenselization[X]) (y : S.strictHenselization) :
    S.residueEval ((p.map (algebraMap S.strictHenselization E)).eval (y : E)) = (p.map (Curves.LocalToGlobal.evRingHom hS)).eval (S.residueEval y) := by
  rw [Curves.LocalToGlobal.eval_map_subalgebra_coe, eval_map]
  exact (eval₂_at_apply (Curves.LocalToGlobal.evRingHom hS) y).symm

theorem _root_.Foliation.Curves.LocalToGlobal.isRoot_iff_eval_map_subalgebra (T : Subalgebra k E) (q : T[X]) (p : E[X]) (hq : q.map (algebraMap T E) = p) (y : T) :
    q.IsRoot y ↔ p.eval (y : E) = 0 := by
  rw [IsRoot.def, ← hq, Curves.LocalToGlobal.eval_map_subalgebra_coe]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

theorem _root_.Foliation.Curves.LocalToGlobal.derivative_eval_map_subalgebra (T : Subalgebra k E) (q : T[X]) (p : E[X]) (hq : q.map (algebraMap T E) = p) (y : T) :
    ((q.derivative.eval y : T) : E) = p.derivative.eval (y : E) := by
  rw [← hq, derivative_map, Curves.LocalToGlobal.eval_map_subalgebra_coe]

theorem _root_.Foliation.Curves.LocalToGlobal.eval_lift_subalgebra_coe (T : Subalgebra k E) (q : T[X]) (p : E[X]) (hq : q.map (algebraMap T E) = p) (y : T) :
    ((q.eval y : T) : E) = p.eval (y : E) := by
  rw [← hq, Curves.LocalToGlobal.eval_map_subalgebra_coe]

end Setting

end Foliation.CodimOne.CurvesInputs
