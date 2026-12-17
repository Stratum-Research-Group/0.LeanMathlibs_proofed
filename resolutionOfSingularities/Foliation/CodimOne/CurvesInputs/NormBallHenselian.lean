import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.IntegralPolynomialNorms
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ev_zero_of_isStdRg (hS : S.IsStandardRings) : S.residueEval 0 = 0 := by simpa using hS.residueEval_algebraMap 0

theorem ev_one_of_isStdRg (hS : S.IsStandardRings) : S.residueEval 1 = 1 := by simpa using hS.residueEval_algebraMap 1

theorem norm_algebraMap_le_one_of_isStdRg (hS : S.IsStandardRings) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hS.frame_standard.1.2.2.norm_algebraMap_eq_one c hc).le

theorem mem_Oc_iff_of_isStdRg (hS : S.IsStandardRings) {h : E} : h ∈ S.valuationRingPreimage ↔ h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1 := by
  rw [← SetLike.mem_coe, coe_Oc_eq_norm_ev_le_one_of_isStdRg hS]; rfl

theorem oc_le_strictHensel_of_isStdRg (hS : S.IsStandardRings) : S.valuationRingPreimage ≤ S.strictHenselization := fun _ h => ((mem_Oc_iff_of_isStdRg hS).1 h).1

noncomputable def evAlgHomOfLe_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) : H →ₐ[k] Ω :=
  (evAlgHom_of_isStdRg hS).comp (Subalgebra.inclusion hHO)

@[simp] theorem evAlgHomOfLe_apply_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (x : H) :
    evAlgHomOfLe_of_isStdRg hS hHO x = S.residueEval x := rfl

theorem coe_eval_map_inclusion_eq_aeval' {I H : Subalgebra k E} (h : I ≤ H) (f : Polynomial I) (y : H) :
    (((f.map (Subalgebra.inclusion h : I →+* H)).eval y : H) : E) = aeval (y : E) f := by
  rw [eval_map, aeval_def]
  rw [show (((f.eval₂ (Subalgebra.inclusion h : I →+* H) y) : H) : E) =
      (H.val : H →+* E) (f.eval₂ (Subalgebra.inclusion h : I →+* H) y) from rfl, hom_eval₂]
  rfl

theorem coe_eval_eq_aeval' {H : Subalgebra k E} (f : Polynomial H) (y : H) :
    ((f.eval y : H) : E) = aeval (y : E) f := by
  rw [aeval_def]
  rw [show ((f.eval y : H) : E) = (H.val : H →+* E) (f.eval₂ (RingHom.id H) y) from rfl, hom_eval₂]
  rfl

def IsLocalInNormBall (S : StrictHenselianSetting k Ω E) (H : Subalgebra k E) : Prop :=
  H ≤ S.valuationRingPreimage ∧ ∀ h ∈ H, ‖S.residueEval h‖ = 1 → h⁻¹ ∈ H

theorem IsLocalInNormBall.le_strictHensel_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H) : H ≤ S.strictHenselization :=
  hH.1.trans (oc_le_strictHensel_of_isStdRg hS)

theorem IsLocalInNormBall.norm_ev_le_one_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H) {h : E} (hh : h ∈ H) :
    ‖S.residueEval h‖ ≤ 1 := ((mem_Oc_iff_of_isStdRg hS).1 (hH.1 hh)).2

theorem isUnit_iff_norm_ev_eq_one_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H) (a : H) :
    IsUnit a ↔ ‖S.residueEval a‖ = 1 := by
  have hO := hH.le_strictHensel_of_isStdRg hS
  constructor
  · rintro ⟨v, rfl⟩
    have e := hS.residueEval_mul _ (hO (v : H).2) _ (hO ((v⁻¹ : Hˣ) : H).2)
    have hv : ((v : H) : E) * (((v⁻¹ : Hˣ) : H) : E) = 1 := by
      rw [← Subalgebra.coe_mul, v.mul_inv, Subalgebra.coe_one]
    rw [hv, ev_one_of_isStdRg hS] at e
    have e' := congrArg norm e
    rw [norm_one, norm_mul] at e'
    have h1 := hH.norm_ev_le_one_of_isStdRg hS (v : H).2
    have h2 := hH.norm_ev_le_one_of_isStdRg hS ((v⁻¹ : Hˣ) : H).2
    have h3 := norm_nonneg (S.residueEval ((v : H) : E))
    have h4 := norm_nonneg (S.residueEval (((v⁻¹ : Hˣ) : H) : E))
    nlinarith
  · intro h
    have ha0 : (a : E) ≠ 0 := by
      intro e; rw [e, ev_zero_of_isStdRg hS, norm_zero] at h; exact zero_ne_one h
    have e1 : a * ⟨(a : E)⁻¹, hH.2 _ a.2 h⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ ha0])
    exact ⟨⟨a, ⟨(a : E)⁻¹, hH.2 _ a.2 h⟩, e1, by rw [mul_comm]; exact e1⟩, rfl⟩

theorem isLocalRing_of_isLocalInNormBall_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H) :
    IsLocalRing H := by
  have : Nontrivial H := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : ‖S.residueEval a‖ = 1
  · exact Or.inl ((isUnit_iff_norm_ev_eq_one_of_isStdRg hS hH a).2 h)
  · right
    rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hH]
    have hlt : ‖S.residueEval a‖ < 1 := lt_of_le_of_ne (hH.norm_ev_le_one_of_isStdRg hS a.2) h
    have e : S.residueEval ((1 - a : H) : E) = 1 - S.residueEval a := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_one, ev_sub_of_isStdRg hS S.strictHenselization.one_mem (hH.le_strictHensel_of_isStdRg hS a.2), ev_one_of_isStdRg hS]
    rw [e]
    exact norm_one_sub_eq_one_of_norm_lt_one hlt

theorem mem_maximalIdeal_iff_norm_ev_lt_one_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H) (a : H) :
    a ∈ @maximalIdeal H _ (isLocalRing_of_isLocalInNormBall_of_isStdRg hS hH) ↔ ‖S.residueEval a‖ < 1 := by
  let _ := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hH
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_ev_eq_one_of_isStdRg hS hH]
  exact ⟨fun h => lt_of_le_of_ne (hH.norm_ev_le_one_of_isStdRg hS a.2) h, fun h => h.ne⟩

theorem isHenselianLocalAt_of_isLocalInNormBall_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hH : IsLocalInNormBall S H)
    (hens : ∀ f : Polynomial H, f.Monic → ∀ a0 : H, ‖S.residueEval ((f.eval a0 : H) : E)‖ < 1 →
      ‖S.residueEval ((f.derivative.eval a0 : H) : E)‖ = 1 → ∃ a : H, f.IsRoot a ∧ ‖S.residueEval ((a : E) - a0)‖ < 1) :
    IsHenselianLocalAt H S.positiveValuationSet := by
  let _ := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hH
  refine ⟨{ toIsLocalRing := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hH, is_henselian := ?_ },
    fun h => mem_maximalIdeal_iff_norm_ev_lt_one_of_isStdRg hS hH h⟩
  intro f hf a0 h1 h2
  rw [mem_maximalIdeal_iff_norm_ev_lt_one_of_isStdRg hS hH] at h1
  rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hH] at h2
  obtain ⟨a, ha, hsmall⟩ := hens f hf a0 h1 h2
  refine ⟨a, ha, (mem_maximalIdeal_iff_norm_ev_lt_one_of_isStdRg hS hH _).2 ?_⟩
  rw [Subalgebra.coe_sub]; exact hsmall

theorem isLocalInNormBall_Oc_of_isStdRg (hS : S.IsStandardRings) : IsLocalInNormBall S S.valuationRingPreimage := by
  refine ⟨le_rfl, fun h hh h1 => ?_⟩
  have hO := oc_le_strictHensel_of_isStdRg hS hh
  have h0 : S.residueEval h ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hi := inv_mem_strictHensel_of_isStdRg hS hO h0
  have hne : h ≠ 0 := by intro e; rw [e, ev_zero_of_isStdRg hS] at h0; exact h0 rfl
  have e := hS.residueEval_mul _ hO _ hi
  rw [mul_inv_cancel₀ hne, ev_one_of_isStdRg hS] at e
  rw [mem_Oc_iff_of_isStdRg hS]
  refine ⟨hi, le_of_eq ?_⟩
  have e' := congrArg norm e
  rw [norm_one, norm_mul, h1, one_mul] at e'
  exact e'.symm

theorem isHenselianLocalAt_Oc_Pw_of_isStdRg (hS : S.IsStandardRings) : IsHenselianLocalAt S.valuationRingPreimage S.positiveValuationSet := by
  have hOcO := oc_le_strictHensel_of_isStdRg hS
  haveI : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  refine isHenselianLocalAt_of_isLocalInNormBall_of_isStdRg hS (isLocalInNormBall_Oc_of_isStdRg hS) ?_
  intro f hf a0 h1 h2
  set g := taylor a0 f with hg
  have hgm : g.Monic := by unfold Monic; rw [hg, leadingCoeff_taylor]; exact hf
  set G := g.map (evAlgHomOfLe_of_isStdRg hS hOcO : S.valuationRingPreimage →+* Ω) with hG
  have hGm : G.Monic := hgm.map _
  have hGc : ∀ i, G.coeff i ∈ integerSubalgebra (algClosureInCompletion S.residueField) (norm_algebraMap_le_one_of_isStdRg hS) := fun i => by
    rw [hG, coeff_map]
    refine ⟨hS.residueEval_mem _ (hOcO (g.coeff i).2), ?_⟩
    exact ((mem_Oc_iff_of_isStdRg hS).1 (g.coeff i).2).2
  have hG0 : ‖G.coeff 0‖ < 1 := by rw [hG, coeff_map, hg, taylor_coeff_zero]; exact h1
  have hG1 : ‖G.coeff 1‖ = 1 := by rw [hG, coeff_map, hg, taylor_coeff_one]; exact h2
  obtain ⟨η, hηH, hroot, hsmall⟩ :=
    (isDominatedHenselianSubring_integerSubalgebra (M := algClosureInCompletion S.residueField) (relAlgClosure_relAlgClosure _) (norm_algebraMap_le_one_of_isStdRg hS)).2 G hGm hGc hG0 hG1
  have hηK : η ∈ algClosureInCompletion S.residueField := (show η ∈ normLeOneIn (algClosureInCompletion S.residueField) from hηH).1
  obtain ⟨b0, hb0, hevb0⟩ := hS.residueEval_surj η hηK
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  set g' := g.map (Subalgebra.inclusion hOcO : S.valuationRingPreimage →+* S.strictHenselization) with hg'
  have hg'm : g'.Monic := hgm.map _
  have hGcoef : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => (show G.coeff i ∈ normLeOneIn (algClosureInCompletion S.residueField) from hGc i).2
  have hmap : g'.map (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω) = G := by
    rw [hg', Polynomial.map_map]; rfl
  have hevQ : ∀ (P : Polynomial S.strictHenselization) (b : S.strictHenselization),
      evAlgHom_of_isStdRg hS (P.eval b) = (P.map (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω)).eval (evAlgHom_of_isStdRg hS b) := by
    intro P b
    have := hom_eval₂ P (RingHom.id S.strictHenselization) (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω) b
    rw [RingHom.comp_id] at this
    rw [eval_map]
    exact this
  have hr0 : evAlgHom_of_isStdRg hS (g'.eval ⟨b0, hb0⟩) = 0 := by
    rw [hevQ, hmap, evAlgHom_apply_of_isStdRg]; simp only; rw [hevb0]; exact hroot
  have hmapd : g'.derivative.map (evAlgHom_of_isStdRg hS : S.strictHenselization →+* Ω) = G.derivative := by
    rw [← hmap]
    simp only [hg', derivative_map]
  have hd0 : ‖evAlgHom_of_isStdRg hS (g'.derivative.eval ⟨b0, hb0⟩)‖ = 1 := by
    rw [hevQ, hmapd, evAlgHom_apply_of_isStdRg]; simp only; rw [hevb0]
    exact norm_derivative_eval_eq_one_of_norm_coeff_one hGcoef hG1 hsmall
  have hmem : g'.eval ⟨b0, hb0⟩ ∈ maximalIdeal S.strictHenselization := (hmax _).2 hr0
  have hunit : IsUnit (g'.derivative.eval ⟨b0, hb0⟩) := by
    by_contra hc
    have := (hmax _).1 ((@mem_maximalIdeal S.strictHenselization _ inst.toIsLocalRing _).2 hc)
    have h' : evAlgHom_of_isStdRg hS (g'.derivative.eval ⟨b0, hb0⟩) = 0 := this
    rw [h', norm_zero] at hd0
    exact zero_ne_one hd0
  obtain ⟨c, hcroot, hcsub⟩ := HenselianLocalRing.is_henselian g' hg'm ⟨b0, hb0⟩ hmem hunit
  have hevc : S.residueEval c = η := by
    have h2 : S.residueEval ((c - ⟨b0, hb0⟩ : S.strictHenselization) : E) = 0 := (hmax _).1 hcsub
    rw [Subalgebra.coe_sub, ev_sub_of_isStdRg hS c.2 hb0, hevb0, sub_eq_zero] at h2
    exact h2
  have hcOc : (c : E) ∈ S.valuationRingPreimage := (mem_Oc_iff_of_isStdRg hS).2 ⟨c.2, by rw [hevc]; exact hsmall.le⟩
  refine ⟨⟨c, hcOc⟩ + a0, ?_, ?_⟩
  · have h0 : g.eval ⟨c, hcOc⟩ = 0 := by
      apply Subtype.ext
      rw [coe_eval_eq_aeval', ZeroMemClass.coe_zero]
      have := coe_eval_map_inclusion_eq_aeval' hOcO g c
      rw [hcroot.eq_zero, ZeroMemClass.coe_zero] at this
      exact this.symm
    rw [hg, taylor_eval] at h0
    exact h0
  · rw [Subalgebra.coe_add, add_sub_cancel_right, hevc]; exact hsmall

theorem le_Oc_of_isHenselianLocalAt_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (hH : IsHenselianLocalAt H S.positiveValuationSet) :
    H ≤ S.valuationRingPreimage := by
  intro h hh
  rw [mem_Oc_iff_of_isStdRg hS]
  refine ⟨hHO hh, ?_⟩
  by_contra hgt
  push_neg at hgt
  obtain ⟨inst, hmax⟩ := hH
  have hnm : (⟨h, hh⟩ : H) ∉ @maximalIdeal H _ inst.toIsLocalRing := fun hm => by
    have : ‖S.residueEval h‖ < 1 := (hmax _).1 hm
    linarith
  have hu : IsUnit (⟨h, hh⟩ : H) := by
    by_contra hc
    exact hnm ((@mem_maximalIdeal H _ inst.toIsLocalRing _).2 hc)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : h * (v : E) = 1 := congrArg Subtype.val hv
  have e := hS.residueEval_mul _ (hHO hh) _ (hHO v.2)
  rw [hv', ev_one_of_isStdRg hS] at e
  have e' := congrArg norm e
  rw [norm_one, norm_mul] at e'
  have hvlt : ‖S.residueEval v‖ < 1 := by
    by_contra hc; push_neg at hc; nlinarith [norm_nonneg (S.residueEval v)]
  have hvm : v ∈ @maximalIdeal H _ inst.toIsLocalRing := (hmax v).2 hvlt
  have h1m : (1 : H) ∈ @maximalIdeal H _ inst.toIsLocalRing := by
    rw [← hv]; exact Ideal.mul_mem_left _ _ hvm
  have := (hmax 1).1 h1m
  have h1 : ‖S.residueEval ((1 : H) : E)‖ < 1 := this
  rw [Subalgebra.coe_one, ev_one_of_isStdRg hS, norm_one] at h1
  exact lt_irrefl _ h1

theorem isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization)
    (hH : IsHenselianLocalAt H S.positiveValuationSet) : IsLocalInNormBall S H := by
  refine ⟨le_Oc_of_isHenselianLocalAt_of_isStdRg hS hHO hH, fun h hh h1 => ?_⟩
  obtain ⟨inst, hmax⟩ := hH
  have hnm : (⟨h, hh⟩ : H) ∉ @maximalIdeal H _ inst.toIsLocalRing := fun hm => by
    have : ‖S.residueEval h‖ < 1 := (hmax _).1 hm
    rw [h1] at this; exact lt_irrefl _ this
  have hu : IsUnit (⟨h, hh⟩ : H) := by
    by_contra hc
    exact hnm ((@mem_maximalIdeal H _ inst.toIsLocalRing _).2 hc)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : h * (v : E) = 1 := congrArg Subtype.val hv
  rw [inv_eq_of_mul_eq_one_right hv']
  exact v.2

theorem hensel_root_unique_Oc_of_isStdRg (hS : S.IsStandardRings) {f : Polynomial S.valuationRingPreimage} {a b a0 : S.valuationRingPreimage} (ha : f.IsRoot a)
    (hb : f.IsRoot b) (ha0 : ‖S.residueEval ((a : E) - a0)‖ < 1) (hb0 : ‖S.residueEval ((b : E) - a0)‖ < 1)
    (hd : ‖S.residueEval ((f.derivative.eval a0 : S.valuationRingPreimage) : E)‖ = 1) : a = b := by
  have hD := isLocalInNormBall_Oc_of_isStdRg hS
  let _ := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hD
  have hO := oc_le_strictHensel_of_isStdRg hS
  have hab : ‖S.residueEval ((a : E) - b)‖ < 1 := by
    have e : (a : E) - b = ((a : E) - a0) - ((b : E) - a0) := by ring
    rw [e, ev_sub_of_isStdRg hS (S.strictHenselization.sub_mem (hO a.2) (hO a0.2)) (S.strictHenselization.sub_mem (hO b.2) (hO a0.2))]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha0 ?_)
    rw [norm_neg]; exact hb0
  have hdiff : ‖S.residueEval (((f.derivative.eval a : S.valuationRingPreimage) : E) - ((f.derivative.eval a0 : S.valuationRingPreimage) : E))‖ < 1 := by
    obtain ⟨d, hd'⟩ := sub_dvd_eval_sub a a0 f.derivative
    have e : ((f.derivative.eval a : S.valuationRingPreimage) : E) - ((f.derivative.eval a0 : S.valuationRingPreimage) : E) = ((a : E) - a0) * d := by
      have := congrArg Subtype.val hd'; simpa using this
    rw [e, hS.residueEval_mul _ (S.strictHenselization.sub_mem (hO a.2) (hO a0.2)) _ (hO d.2), norm_mul]
    calc ‖S.residueEval ((a : E) - a0)‖ * ‖S.residueEval d‖ ≤ ‖S.residueEval ((a : E) - a0)‖ * 1 :=
          mul_le_mul_of_nonneg_left ((mem_Oc_iff_of_isStdRg hS).1 d.2).2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact ha0
  have hda : ‖S.residueEval ((f.derivative.eval a : S.valuationRingPreimage) : E)‖ = 1 := by
    have e : ((f.derivative.eval a : S.valuationRingPreimage) : E) =
        ((f.derivative.eval a0 : S.valuationRingPreimage) : E) + (((f.derivative.eval a : S.valuationRingPreimage) : E) - f.derivative.eval a0) :=
      (add_sub_cancel _ _).symm
    rw [e, hS.residueEval_add _ (hO (f.derivative.eval a0).2) _
      (S.strictHenselization.sub_mem (hO (f.derivative.eval a).2) (hO (f.derivative.eval a0).2))]
    rw [ultrametric_norm_add_eq_left (by rw [hd]; exact hdiff), hd]
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha hb ?_ ((isUnit_iff_norm_ev_eq_one_of_isStdRg hS hD _).2 hda)
  rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hD, Subalgebra.coe_sub]
  exact hab.ne

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
