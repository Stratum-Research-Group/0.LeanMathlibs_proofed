import Foliation.AllRanks.Local.RuleLists.ListExistence

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem exists_mem_divisibleValueGroup_ge_w_X_mul_nonneg (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (F : Finset E) (hF : ∀ h ∈ F, h ∈ S.strictHenselization) (C0 : ℝ) :
    ∃ C ∈ divisibleValueGroup S.residueField, 0 ≤ C ∧ C0 ≤ C ∧ ∀ h ∈ F, 0 ≤ S.residueValuation (S.liftedMonomial C * h) := by
  classical
  obtain ⟨γ, hγ, hγ0⟩ := StrictHenselianSetting.exists_pos_mem_divisibleValueGroup hS
  set B : ℝ := ∑ h ∈ F, |addValReal (S.residueEval h)| with hB
  obtain ⟨N, hN⟩ := exists_nat_ge ((B + |C0|) / γ)
  have hNγ : B + |C0| ≤ (N : ℝ) * γ := by rwa [div_le_iff₀ hγ0] at hN
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : (N : ℝ) * γ ∈ divisibleValueGroup S.residueField := by
    have : ((N : ℚ) • γ) = (N : ℝ) * γ := by rw [Rat.smul_def]; push_cast; ring
    rw [← this]; exact Submodule.smul_mem _ _ hγ
  refine ⟨(N : ℝ) * γ, hC, by positivity, by linarith [le_abs_self C0], fun h hh => ?_⟩
  obtain ⟨hX, hXe⟩ := X_mem_Osh_and_ev_X_eq_xpow hS hL1 hC
  unfold residueValuation
  rw [hS.residueEval_mul _ hX _ (hF h hh), hXe]
  apply nu_nonneg_of_eq_zero_or_addValReal_nonneg
  by_cases h0 : S.residueEval h = 0
  · left; rw [h0, mul_zero]
  · right
    have hx0 : S.frame.valuePow ((N : ℝ) * γ) ≠ 0 := hS.frame_standard.2.valuePow_ne_zero _ hC
    rw [addValReal_mul_eq_add hx0 h0, hS.frame_standard.2.addValReal_valuePow _ hC]
    have h1 : |addValReal (S.residueEval h)| ≤ B := by
      rw [hB]
      exact Finset.single_le_sum (f := fun h => |addValReal (S.residueEval h)|) (fun _ _ => abs_nonneg _) hh
    have h2 := neg_abs_le (addValReal (S.residueEval h))
    linarith [abs_nonneg C0]

theorem gE_D2_exSt_with_constant_ge (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S)
    (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E) (genA nd : Finset E) (sI : Fin S.dim → E) (g1 : E)
    (dco : E → Fin S.dim → E) (scaled : Finset E)
    (hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s) (hPos : ∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ)
    (hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime)
    (hgenA : (genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing)
    (hnd : (∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b)
    (hsI : ∀ i, MemRingOutsidePrime S (sI i) ∧ IsIntegral S.affineRing (sI i * S.regularParams i))
    (hg1 : g1 ∈ Mon ∧ MemRingOutsidePrime S g1 ∧ 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos)
    (hdco : ∀ dd ∈ Div, dd = ∑ i, S.regularParams i * dco dd i ∧ ∀ i, dco dd i ∈ S.kummerNormalization ∧ dco dd i ∈ scaled)
    (hscaled : ∀ h ∈ scaled, h ∈ S.strictHenselization) (C0 : ℝ) :
    ∃ (C M0 : ℝ) (S0 : Finset Ω) (Dn : S.extendedTower.Index → Ω → Ω) (Mx : ℕ), C0 ≤ C ∧
      (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, Dn, Mx⟩ : TowerChartList S).IsValid := by
  classical
  have hS := hSG.toIsStandardRings
  have hL1 := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  have hL3 : MemScaledHenselizationForLargeExponents S := CodimOne.CurvesInputs.memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS hL1
  have hL4 : ScaledHenselizationPassesDown S := CodimOne.CurvesInputs.scaledHenselizationPassesDown_of_coefficientFieldLifts hS hL1
  obtain ⟨C, hCΓ, hC0, hCC0, hCw⟩ := exists_mem_divisibleValueGroup_ge_w_X_mul_nonneg hS hL1 scaled hscaled C0
  let mp : Finset E := Mon ∪ nd ∪ Finset.univ.image sI
  let F : Finset E := genA ∪ mp.image (fun s => s / S.residueEvalInv (S.residueEval s)) ∪ scaled.image (fun h => S.liftedMonomial C * h)
  have hmp : ∀ s ∈ mp, MemRingOutsidePrime S s := by
    intro s hs
    simp only [mp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with (hs | hs) | ⟨i, rfl⟩
    · exact hMon s hs
    · exact hnd.1 s hs
    · exact (hsI i).1
  have hFmem : ∀ h ∈ F, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h := by
    intro h hh
    simp only [F, Finset.mem_union, Finset.mem_image] at hh
    rcases hh with (hh | ⟨s, hs, rfl⟩) | ⟨g, hg, rfl⟩
    · have hA : h ∈ S.affineRing := hgenA.1 hh
      exact ⟨O_le_Osh_of_isStandardRings hS (A_le_O_of_isStandardRings hS hA), hS.residueValuation_nonneg_of_mem_affineRing h hA⟩
    · exact div_up_ev_mem_Osh_w_nonneg hS hL1 (mem_Osh_of_memRingOutsidePrime hS (hmp s hs)) (ev_ne_zero_of_memRingOutsidePrime hS (hmp s hs))
    · exact ⟨S.strictHenselization.mul_mem (X_mem_Osh_and_ev_X_eq_xpow hS hL1 hCΓ).1 (hscaled g hg), hCw g hg⟩
  have hlistF : ∀ {Mx : ℕ} {M0 : ℝ} {S0 : Finset Ω} {Dn : S.extendedTower.Index → Ω → Ω},
      ∀ h ∈ (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, Dn, Mx⟩ : TowerChartList S).requiredList, h ∈ F := by
    intro Mx M0 S0 Dn h hh
    simp only [TowerChartList.requiredList, TowerChartList.unscaledList, TowerChartList.monomialsPlus, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Set.mem_range] at hh
    simp only [F, mp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hh with (hh | ⟨s, hs, rfl⟩) | ⟨g, hg, rfl⟩
    · exact Or.inl (Or.inl hh)
    · refine Or.inl (Or.inr ⟨s, ?_, rfl⟩)
      rcases hs with (hs | hs) | ⟨i, rfl⟩
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr ⟨i, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
  obtain ⟨M0, hM0Γ, hM00, hM0⟩ := exists_divisibleValueGroup_bound_mem_valuationRingScaledHenselization hL3 F hFmem
  obtain ⟨S0, hS0O, hS0⟩ := exists_finset_normLeOneIn_of_scaledHenselizationPassesDown hL4 hM0Γ F (fun h hh => hM0 h hh _ fun _ => ⟨hM0Γ, le_rfl⟩)
  choose Dn hDn1 hDn2 hDn3 using exists_denominator_over_lower_tower S
  obtain ⟨Mx, hMx0, hMx⟩ := exists_pos_nat_forall_lt_mul (∑ j, |addValReal (S.frame.valueCoord j)|) Pos (fun γ hγ => (hPos γ hγ).2)
  refine ⟨C, M0, S0, Dn, Mx, hCC0, ?_⟩
  exact
    { monomials_mem := hMon
      positiveValues_spec := hPos
      divisors_mem := hDiv
      affineGenerators_spec := hgenA
      coordNumDen_spec := hnd
      paramIntegralityFactor_spec := hsI
      positiveMonomial_spec := hg1
      divisorCofactors_spec := hdco
      scaleConstant_spec := ⟨hCΓ, hC0, fun h hh => ⟨hscaled h hh, hCw h hh⟩⟩
      minScale_spec := ⟨hM0Γ, hM00, fun h hh M hM => hM0 h (hlistF h hh) M hM⟩
      requiredConstants_spec := ⟨hS0O, fun h hh Bq hBq hsub => hS0 h (hlistF h hh) Bq hBq hsub⟩
      towerDenominator_spec := fun p a => ⟨hDn1 p a, hDn2 p a, hDn3 p a⟩
      monomialValuationBound_spec := ⟨hMx0, hMx⟩ }

end Foliation.AllRanks.Local.TerminalCase
