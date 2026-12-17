import Foliation.AllRanks.Local.RuleLists.ChartRulesMet
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingStatement
import Foliation.CodimOne.CurvesInputs.BoundedEvaluationHenselian
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.CodimOne.ExponentLists.ExponentArithmetic

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

structure HasSettingValuationFacts (S : StrictHenselianSetting k Ω E) : Prop where
  b2L1 : CoefficientFieldLifts S
  b2L2 : ValuationRingPreimageHenselian S
  b2L4 : ScaledHenselizationPassesDown S
  b2D5 : ChartScaledHenselizationIsRegular S
  c1L1 : MonomialExpansionFacts S.residueField S.frame
  c1L7 : ChartRingsRegularHenselisation S.residueField S.frame
  c1D5mon : BaseMonomialMembership S.residueField S.frame

theorem hasSettingValuationFacts_of_toIsStandardRings (hS : S.IsStandardRings) : HasSettingValuationFacts S := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -, -, -, -, -, -, h7, hmon, -, -, -, -, h10, -⟩ :=
    allStatements_of_std S.residueField S.frame hS.frame_standard
  have h1 := coefficientFieldLifts_of_toIsStandardRings hS
  exact ⟨h1, CodimOne.CurvesInputs.valuationRingPreimageHenselian_of_isStandardRings hS, CodimOne.CurvesInputs.scaledHenselizationPassesDown_of_coefficientFieldLifts hS h1,
    CodimOne.CurvesInputs.chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS h1 hL1 h7 h10, hL1, h7, hmon⟩

theorem up_mul_of_toIsStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  obtain ⟨ha1, ha2⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 ha
  obtain ⟨hb1, hb2⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 hb
  have hm : S.residueEvalInv a * S.residueEvalInv b ∈ S.liftFieldAlgClosure := mul_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 ha1 hb1
  have he : S.residueEval (S.residueEvalInv a * S.residueEvalInv b) = a * b := by rw [hS.residueEval_mul _ ha1.1 _ hb1.1, ha2, hb2]
  rw [← he, up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS hm]

theorem up_one_of_toIsStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) : S.residueEvalInv 1 = 1 := by
  have h := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (algClosureInCompletion S.residueField).one_mem
  have h1' : (1 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.one_mem, isAlgebraic_one⟩
  exact eq_of_ev_eq_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 h.1 h1' (by rw [h.2, ev_one_of_isStandardRings hS])

theorem X_add_of_mem_divisibleValueGroup (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b := by
  have hF := hS.frame_standard.2
  unfold liftedMonomial
  rw [hF.valuePow_add a ha b hb, up_mul_of_toIsStandardRings hS h1 (hF.valuePow_mem a ha) (hF.valuePow_mem b hb)]

theorem X_zero_of_toIsStandardRings (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial
  rw [Curves.Local.Derivations.xpow_zero hS.frame_standard.2, up_one_of_toIsStandardRings hS h1]

theorem X_nat_mul_of_mem_divisibleValueGroup (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) (n : ℕ) :
    S.liftedMonomial ((n : ℝ) * a) = S.liftedMonomial a ^ n := by
  induction n with
  | zero => simp [X_zero_of_toIsStandardRings hS h1]
  | succ n ih =>
    have hn : (n : ℝ) * a ∈ divisibleValueGroup S.residueField := by
      have := Submodule.smul_mem (divisibleValueGroup S.residueField) (n : ℚ) ha
      rwa [Rat.smul_def, Rat.cast_natCast] at this
    rw [Nat.cast_succ, add_mul, one_mul, X_add_of_mem_divisibleValueGroup hS h1 hn ha, ih, pow_succ]

theorem X_sum_nat_mul_of_mem_divisibleValueGroup (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {ι : Type*} (s : Finset ι) (n : ι → ℕ) (g : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ divisibleValueGroup S.residueField) :
    S.liftedMonomial (∑ i ∈ s, (n i : ℝ) * g i) = ∏ i ∈ s, S.liftedMonomial (g i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [X_zero_of_toIsStandardRings hS h1]
  | insert i s hi ih =>
    have hgi := hg i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, g j ∈ divisibleValueGroup S.residueField := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hn : (n i : ℝ) * g i ∈ divisibleValueGroup S.residueField := by
      have := Submodule.smul_mem (divisibleValueGroup S.residueField) (n i : ℚ) hgi
      rwa [Rat.smul_def, Rat.cast_natCast] at this
    have hsum : ∑ j ∈ s, (n j : ℝ) * g j ∈ divisibleValueGroup S.residueField := Submodule.sum_mem _ fun j hj => by
      have := Submodule.smul_mem (divisibleValueGroup S.residueField) (n j : ℚ) (hs j hj)
      rwa [Rat.smul_def, Rat.cast_natCast] at this
    rw [Finset.sum_insert hi, Finset.prod_insert hi, X_add_of_mem_divisibleValueGroup hS h1 hn hsum, X_nat_mul_of_mem_divisibleValueGroup hS h1 hgi, ih hs]

theorem X_ne_zero_of_mem_divisibleValueGroup (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField) : S.liftedMonomial a ≠ 0 := by
  intro h
  have := (X_mem_Osh_and_ev_X_eq_xpow hS h1 ha).2
  rw [h, ev_zero_of_isStandardRings hS] at this
  exact hS.frame_standard.2.valuePow_ne_zero a ha this.symm

variable {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem mem_divisibleValueGroup_of_mem_Lat (hc : c.IsTowerChart) {N : ℝ} (hN : N ∈ c.lattice) : N ∈ divisibleValueGroup S.residueField :=
  Curves.Local.Uniformization.mem_divisibleValueGroup_of_mem_lat hc hN

theorem mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules (hm : MeetsTowerChartRules S L Cq c M) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice := fun i => ⟨hM i, (hm.2.2.2.2.2.2.2.1 i).2.1.1⟩

theorem mem_span_gam_of_xpow_mem_R (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {N : ℝ} (hN : N ∈ divisibleValueGroup S.residueField)
    (hx : S.frame.valuePow N ∈ c.stageRing 0) : N ∈ Submodule.span ℕ (Set.range c.exponent) := by
  have h := (hP.c1D5mon c.toBaseChart hc.isBaseChart N hN).1.1 hx
  show N ∈ (Submodule.span ℕ (Set.range c.exponent)).toAddSubmonoid
  rw [Submodule.span_nat_eq_addSubmonoidClosure]
  exact h

theorem xpow_mem_R_of_mem_span_gam (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {N : ℝ} (hN : N ∈ divisibleValueGroup S.residueField)
    (h : N ∈ Submodule.span ℕ (Set.range c.exponent)) : S.frame.valuePow N ∈ c.stageRing 0 := by
  refine (hP.c1D5mon c.toBaseChart hc.isBaseChart N hN).1.2 ?_
  have h' : N ∈ (Submodule.span ℕ (Set.range c.exponent)).toAddSubmonoid := h
  rwa [Submodule.span_nat_eq_addSubmonoidClosure] at h'

noncomputable def toMonomialChart (hc : c.IsTowerChart) : CodimOne.ExponentLists.MonomialChart S.frame.valueRank :=
  ⟨c.exponent, hc.isBaseChart.exponent_pos, (LinearIndependent.iff_fractionRing ℤ ℚ).1 hc.isBaseChart.exponent_linearIndependent⟩

theorem list_subset_R_of_meetsTowerChartRules (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : L.requiredList ⊆ S.chartScaledHenselization c M := by
  intro h hh
  have hc : c.IsTowerChart := hm.1
  have hBq : IsHenselianNormalSubring S (c.stageRing S.extendedTower.numBlocks) := CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS hP.c1L7 c hc
  have h0 := hL.requiredConstants_spec.2 h hh (c.stageRing S.extendedTower.numBlocks) hBq hm.2.1
  have hle := hP.b2L4.2 L.minScale M hL.minScale_spec.1 hM (c.stageRing S.extendedTower.numBlocks) hBq
    (fun i => CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) (hm.2.2.2.2.2.2.2.1 i).2.2.2)
  exact hle h0

theorem n_mem_R_of_meetsTowerChartRules (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (i : Fin S.dim) : S.regularParams i ∈ S.chartScaledHenselization c M := by
  have hc : c.IsTowerChart := hm.1
  have hX := CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing hP.b2L1 hS hP.c1L7 hc M (hm.2.2.2.2.2.2.2.1 i).2.1.2
  have hne := X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (hM i)
  have e : S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
    unfold scaledParam; field_simp
  rw [e]; exact (S.chartScaledHenselization c M).mul_mem hX (CodimOne.CurvesInputs.omega_mem_R' c M i)

theorem exists_pos_coeffs_gam_of_mem_Pos (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hm : MeetsTowerChartRules S L Cq c M) {γ : ℝ}
    (hγ : γ ∈ L.positiveValues) : ∃ b : Fin S.frame.valueRank → ℤ, (∀ i, 1 ≤ b i) ∧ γ = ∑ i, (b i : ℝ) * c.exponent i := by
  have hc : c.IsTowerChart := hm.1
  have hF := hS.frame_standard.2
  have hMx : (0 : ℝ) < L.monomialValuationBound := by exact_mod_cast hL.monomialValuationBound_spec.1
  have hxj : ∀ j, |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound ∈ divisibleValueGroup S.residueField := fun j => by
    have := ratCast_mul_mem_divisibleValueGroup (Curves.Local.Uniformization.abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS (S.frame.valueCoord j))) ((1 : ℚ) / L.monomialValuationBound)
    push_cast at this
    rw [div_eq_mul_inv, mul_comm]; simpa using this
  have he : ∀ j, (toMonomialChart hc).IsExponent (|addValReal (S.frame.valueCoord j)| / L.monomialValuationBound) := fun j =>
    mem_span_gam_of_xpow_mem_R hP hc (hxj j) (hm.2.2.2.2.2.2.2.2.1 j).2
  have hga : (toMonomialChart hc).IsExponent (γ - ∑ j, |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound) :=
    mem_span_gam_of_xpow_mem_R hP hc (sub_mem (hL.positiveValues_spec γ hγ).1 (sum_mem fun j _ => hxj j)) (hm.2.2.2.2.2.2.2.2.2.1 γ hγ).2
  have hind := CodimOne.ExponentLists.linearIndependent_abs_div_natCast (fun j => addValReal (S.frame.valueCoord j)) hF.valueCoord_linearIndependent L.monomialValuationBound hL.monomialValuationBound_spec.1
  obtain ⟨n, hn1, hn⟩ := CodimOne.ExponentLists.exists_nat_combination_all_ge_one_of_linearIndependent (c := toMonomialChart hc)
    (fun j => |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound) he hind γ hga
  refine ⟨fun i => (n i : ℤ), fun i => by show (1 : ℤ) ≤ (n i : ℤ); exact_mod_cast hn1 i, ?_⟩
  rw [← hn]
  simp only [Int.cast_natCast]
  rfl

theorem exists_unit_mul_prod_chartMonomialCoord_of_mem_Mon (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) {s : E} (hs : s ∈ L.monomials) :
    ∃ v ∈ S.chartScaledHenselization c M, v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c M ∧ ∃ b : Fin S.frame.valueRank → ℕ, s = v * ∏ i, S.chartMonomialCoord c i ^ b i := by
  classical
  have hc : c.IsTowerChart := hm.1
  have hF := hS.frame_standard.2
  have h1 := hP.b2L1
  have hMl := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM
  have hA : MemRingOutsidePrime S s := hL.monomials_mem s hs
  have hsOsh := mem_Osh_of_memRingOutsidePrime hS hA
  set φ := S.residueEval s with hφdef
  have hφ0 : φ ≠ 0 := ev_ne_zero_of_memRingOutsidePrime hS hA
  have hφK : φ ∈ algClosureInCompletion S.residueField := hS.residueEval_mem s hsOsh
  have hmp : s ∈ L.monomialsPlus := Or.inl (Or.inl hs)
  obtain ⟨-, hvL, hm1, hm2, hm3⟩ := hm.2.2.1 s hmp
  have hvG : addValReal φ ∈ divisibleValueGroup S.residueField := addValReal_mem_divisibleValueGroup_of_toIsStandardRings hS φ

  have hv0 : 0 ≤ addValReal φ := by
    obtain ⟨a, ha, -⟩ := hA
    have := hS.residueValuation_nonneg_of_mem_affineRing s (ha ▸ a.2)
    unfold residueValuation at this
    rw [← hφdef, nu_eq_addValReal_of_ne_zero hφ0] at this
    exact_mod_cast this
  rw [abs_of_nonneg hv0] at hm3
  obtain ⟨n, hn⟩ := (CodimOne.ExponentLists.MonomialChart.isExponent_iff_exists_nat_combination (c := toMonomialChart hc)).1 (mem_span_gam_of_xpow_mem_R hP hc hvG hm3)

  have hu1L : s / S.residueEvalInv (S.residueEval s) ∈ L.requiredList := Or.inl (Or.inr ⟨s, hmp, rfl⟩)
  have hu1R := list_subset_R_of_meetsTowerChartRules hS hP hL hM hm hu1L
  obtain ⟨hupK, hupev⟩ := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 hφK
  have hup0 : S.residueEvalInv φ ≠ 0 := by
    intro h; apply hφ0; rw [← hupev, h, ev_zero_of_isStandardRings hS]
  have hu1ev : S.residueEval (s / S.residueEvalInv φ) = 1 := by
    have hi : (S.residueEvalInv φ)⁻¹ ∈ S.liftFieldAlgClosure := inv_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1 hupK
    rw [div_eq_mul_inv, hS.residueEval_mul _ hsOsh _ hi.1]
    have h2 := hS.residueEval_mul _ hupK.1 _ hi.1
    rw [mul_inv_cancel₀ hup0, ev_one_of_isStandardRings hS, hupev] at h2
    rw [← hφdef, eq_inv_of_mul_eq_one_right h2.symm, mul_inv_cancel₀ hφ0]
  obtain ⟨-, hu1inv⟩ := CodimOne.CurvesInputs.inv_mem_R_of_norm_ev_not_lt_one hS hP.b2L2 hP.b2D5 hc hMl hu1R (by rw [hu1ev]; simp)

  have hxmK : S.frame.valuePow (-addValReal φ) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ (neg_mem hvG)
  have hxpK : S.frame.valuePow (addValReal φ) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hvG
  have hu2R : S.residueEvalInv (S.frame.valuePow (-addValReal φ) * φ) ∈ S.chartScaledHenselization c M := CodimOne.CurvesInputs.up_mem_R h1 hS hP.c1L7 hc M hm1
  have hu2iR : S.residueEvalInv (S.frame.valuePow (addValReal φ) * φ⁻¹) ∈ S.chartScaledHenselization c M := CodimOne.CurvesInputs.up_mem_R h1 hS hP.c1L7 hc M hm2
  have hxx : S.frame.valuePow (-addValReal φ) * S.frame.valuePow (addValReal φ) = 1 := by
    rw [← hF.valuePow_add _ (neg_mem hvG) _ hvG, neg_add_cancel, Curves.Local.Derivations.xpow_zero hF]
  have hu2u : S.residueEvalInv (S.frame.valuePow (-addValReal φ) * φ) * S.residueEvalInv (S.frame.valuePow (addValReal φ) * φ⁻¹) = 1 := by
    rw [← up_mul_of_toIsStandardRings hS h1 (mul_mem hxmK hφK) (mul_mem hxpK (inv_mem hφK))]
    rw [show S.frame.valuePow (-addValReal φ) * φ * (S.frame.valuePow (addValReal φ) * φ⁻¹) =
      (S.frame.valuePow (-addValReal φ) * S.frame.valuePow (addValReal φ)) * (φ * φ⁻¹) by ring, hxx, mul_inv_cancel₀ hφ0, one_mul,
      up_one_of_toIsStandardRings hS h1]
  have hu20 : S.residueEvalInv (S.frame.valuePow (-addValReal φ) * φ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hu2u; exact zero_ne_one hu2u
  have hu1 : s / S.residueEvalInv φ ≠ 0 := div_ne_zero (by intro h; apply hφ0; rw [hφdef, h, ev_zero_of_isStandardRings hS]) hup0
  refine ⟨(s / S.residueEvalInv φ) * S.residueEvalInv (S.frame.valuePow (-addValReal φ) * φ), (S.chartScaledHenselization c M).mul_mem hu1R hu2R, mul_ne_zero hu1 hu20,
    ?_, n, ?_⟩
  · rw [mul_inv]
    have : (S.residueEvalInv (S.frame.valuePow (-addValReal φ) * φ))⁻¹ = S.residueEvalInv (S.frame.valuePow (addValReal φ) * φ⁻¹) :=
      (eq_inv_of_mul_eq_one_right hu2u).symm
    rw [this]
    exact (S.chartScaledHenselization c M).mul_mem hu1inv hu2iR
  · have hprod : ∏ i, S.chartMonomialCoord c i ^ n i = S.liftedMonomial (addValReal φ) := by
      rw [← hn]
      unfold chartMonomialCoord
      exact (X_sum_nat_mul_of_mem_divisibleValueGroup hS h1 Finset.univ n c.exponent fun i _ => hc.isBaseChart.exponent_mem i).symm
    rw [hprod]
    unfold liftedMonomial
    rw [mul_assoc, ← up_mul_of_toIsStandardRings hS h1 (mul_mem hxmK hφK) hxpK,
      show S.frame.valuePow (-addValReal φ) * φ * S.frame.valuePow (addValReal φ) = (S.frame.valuePow (-addValReal φ) * S.frame.valuePow (addValReal φ)) * φ by ring,
      hxx, one_mul, div_mul_cancel₀ _ hup0]

theorem exists_prod_chartMonomialCoord_mul_of_mem_Div (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) {dd : E} (hdd : dd ∈ L.divisors) :
    ∃ g ∈ S.chartScaledHenselization c M, dd = (∏ i, S.chartMonomialCoord c i) * g := by
  classical
  have hc : c.IsTowerChart := hm.1
  have h1 := hP.b2L1
  have hgam : ∀ i, c.exponent i ∈ divisibleValueGroup S.residueField := hc.isBaseChart.exponent_mem
  obtain ⟨b, hb1, hb⟩ := exists_pos_coeffs_gam_of_mem_Pos hS hP hL hm hL.positiveMonomial_spec.2.2.2
  have hCG := hL.scaleConstant_spec.1
  have hg1G : realValuation S L.positiveMonomial ∈ divisibleValueGroup S.residueField := (hL.positiveValues_spec _ hL.positiveMonomial_spec.2.2.2).1

  let bn : Fin S.frame.valueRank → ℕ := fun k => (b k - 1).toNat
  have hbn : ∀ k, ((bn k : ℕ) : ℝ) = (b k : ℝ) - 1 := fun k => by
    have : ((b k - 1).toNat : ℤ) = b k - 1 := Int.toNat_of_nonneg (by linarith [hb1 k])
    have h' : (((b k - 1).toNat : ℤ) : ℝ) = ((b k - 1 : ℤ) : ℝ) := by rw [this]
    push_cast at h'; exact h'
  have hsumG : ∑ k, (bn k : ℝ) * c.exponent k ∈ divisibleValueGroup S.residueField := Submodule.sum_mem _ fun k _ => by
    have := Submodule.smul_mem (divisibleValueGroup S.residueField) (bn k : ℚ) (hgam k)
    rwa [Rat.smul_def, Rat.cast_natCast] at this
  have hsumS : ∑ k, (bn k : ℝ) * c.exponent k ∈ Submodule.span ℕ (Set.range c.exponent) :=
    Submodule.sum_mem _ fun k _ => by
      have := Submodule.smul_mem (Submodule.span ℕ (Set.range c.exponent)) (bn k) (Submodule.subset_span ⟨k, rfl⟩)
      rwa [nsmul_eq_mul] at this
  have hgG : ∑ k, c.exponent k ∈ divisibleValueGroup S.residueField := Submodule.sum_mem _ fun k _ => hgam k
  let N : Fin S.dim → ℝ := fun i => (M i - L.scaleConstant - realValuation S L.positiveMonomial) + ∑ k, (bn k : ℝ) * c.exponent k
  have hNG : ∀ i, N i ∈ divisibleValueGroup S.residueField := fun i => add_mem (sub_mem (sub_mem (hM i) hCG) hg1G) hsumG
  have hNR : ∀ i, S.liftedMonomial (N i) ∈ S.chartScaledHenselization c M := fun i => by
    refine CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing h1 hS hP.c1L7 hc M (xpow_mem_R_of_mem_span_gam hP hc (hNG i) (Submodule.add_mem _ ?_ hsumS))
    exact mem_span_gam_of_xpow_mem_R hP hc (sub_mem (sub_mem (hM i) hCG) hg1G) (hm.2.2.2.2.2.2.2.2.2.2.2 i).2.2
  have hMeq : ∀ i, M i = ∑ k, c.exponent k + N i + L.scaleConstant := fun i => by
    have hw : realValuation S L.positiveMonomial = ∑ k, (b k : ℝ) * c.exponent k := hb
    simp only [N, hbn, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [hw]; ring
  have hXM : ∀ i, S.liftedMonomial (M i) = S.liftedMonomial (∑ k, c.exponent k) * S.liftedMonomial (N i) * S.liftedMonomial L.scaleConstant := fun i => by
    rw [hMeq i, X_add_of_mem_divisibleValueGroup hS h1 (add_mem hgG (hNG i)) hCG, X_add_of_mem_divisibleValueGroup hS h1 hgG (hNG i)]
  have hprod : ∏ i, S.chartMonomialCoord c i = S.liftedMonomial (∑ k, c.exponent k) := by
    have := X_sum_nat_mul_of_mem_divisibleValueGroup hS h1 Finset.univ (fun _ => 1) c.exponent fun i _ => hgam i
    simp only [Nat.cast_one, one_mul, pow_one] at this
    rw [this]; rfl
  obtain ⟨hdd1, hdd2⟩ := hL.divisorCofactors_spec dd hdd
  refine ⟨∑ i, S.liftedMonomial (N i) * S.scaledParam M i * (S.liftedMonomial L.scaleConstant * L.divisorCofactors dd i), ?_, ?_⟩
  · refine Subalgebra.sum_mem _ fun i _ => (S.chartScaledHenselization c M).mul_mem ((S.chartScaledHenselization c M).mul_mem (hNR i) (CodimOne.CurvesInputs.omega_mem_R' c M i)) ?_
    exact list_subset_R_of_meetsTowerChartRules hS hP hL hM hm (Or.inr ⟨_, (hdd2 i).2, rfl⟩)
  · refine hdd1.trans ?_
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne := X_ne_zero_of_mem_divisibleValueGroup hS h1 (hM i)
    have hn : S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by unfold scaledParam; field_simp
    rw [hn, hXM i]; ring

theorem ev_eq_zero_iff_mem_scaledParamIdeal (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (x : S.chartScaledHenselization c M) : S.residueEval (x : E) = 0 ↔ x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M := by
  have hc : c.IsTowerChart := hm.1
  have hMl := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM
  refine ⟨fun h0 => CodimOne.CurvesInputs.mem_scaledParamIdeal_of_mem_R_of_ev_eq_zero hP.b2L1 hS hP.b2L2 hP.b2D5 hP.c1L7 hc hMl x h0, fun hx => ?_⟩
  have hOsh : ∀ y ∈ S.chartScaledHenselization c M, y ∈ S.strictHenselization := fun y hy => CodimOne.CurvesInputs.R_le_Osh hS hP.b2L2 hP.b2D5 hc hMl hy
  have hevω := CodimOne.CurvesInputs.ev_omega_eq_zero hP.b2L2 hM
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro a ⟨i, hi⟩; rw [hi, hevω]
  · exact ev_zero_of_isStandardRings hS
  · intro a b _ _ ha hb
    show S.residueEval ((a : E) + b) = 0
    rw [hS.residueEval_add _ (hOsh _ a.2) _ (hOsh _ b.2), ha, hb, add_zero]
  · intro r a _ ha
    show S.residueEval ((r : E) * a) = 0
    rw [hS.residueEval_mul _ (hOsh _ r.2) _ (hOsh _ a.2), ha, mul_zero]

end Foliation.AllRanks.Local.RuleLists
