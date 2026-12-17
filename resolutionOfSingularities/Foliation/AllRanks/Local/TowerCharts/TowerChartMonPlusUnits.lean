import Foliation.AllRanks.Local.TowerCharts.TowerChartFields

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists GradedData CodimOne.CurvesInputs TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem exists_unit_mul_monomial_of_mem_monomialsPlus (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) {s : E} (hmp : s ∈ L.monomialsPlus) (hA : MemRingOutsidePrime S s) :
    ∃ v ∈ S.chartScaledHenselization c M, v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c M ∧ ∃ b : Fin S.frame.valueRank → ℕ, s = v * ∏ i, S.chartMonomialCoord c i ^ b i := by
  classical
  have hc : c.IsTowerChart := hm.1
  have hF := hS.frame_standard.2
  have h1 := hP.b2L1
  have hMl := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM
  have hsOsh := mem_Osh_of_memRingOutsidePrime hS hA
  set φ := S.residueEval s with hφdef
  have hφ0 : φ ≠ 0 := ev_ne_zero_of_memRingOutsidePrime hS hA
  have hφK : φ ∈ algClosureInCompletion S.residueField := hS.residueEval_mem s hsOsh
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
  obtain ⟨-, hu1inv⟩ := inv_mem_R_of_norm_ev_not_lt_one hS hP.b2L2 hP.b2D5 hc hMl hu1R (by rw [hu1ev]; simp)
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

end Foliation.AllRanks.Local.TowerCharts
