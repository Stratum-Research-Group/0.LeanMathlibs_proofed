import Foliation.AllRanks.Local.TerminalCase.ScaledListCofactors

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem exists_scaledList_of_finsets (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S)
    (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E) (genA nd : Finset E) (sI : Fin S.dim → E) (g1 : E)
    (dco : E → Fin S.dim → E) (scaled : Finset E)
    (hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s) (hPos : ∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ)
    (hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime)
    (hgenA : (genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing)
    (hnd : (∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b)
    (hsI : ∀ i, MemRingOutsidePrime S (sI i) ∧ IsIntegral S.affineRing (sI i * S.regularParams i))
    (hg1 : g1 ∈ Mon ∧ MemRingOutsidePrime S g1 ∧ 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos)
    (hdco : ∀ dd ∈ Div, dd = ∑ i, S.regularParams i * dco dd i ∧ ∀ i, dco dd i ∈ S.kummerNormalization ∧ dco dd i ∈ scaled)
    (hscaled : ∀ h ∈ scaled, h ∈ S.strictHenselization) (extra : Finset E) (hextra : ∀ h ∈ extra, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h)
    (C0 : ℝ) :
    ∃ (C M0 : ℝ) (S0 : Finset Ω) (Mx : ℕ), C0 ≤ C ∧
      (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, chosenLeadingCoeff S, Mx⟩ : TowerChartList S).IsValid ∧
      ∀ h ∈ extra, (∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) → h ∈ S.valuationRingScaledHenselization M) ∧
        ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq → (S0 : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent M0) := by
  classical
  have hS := hSG.toIsStandardRings
  have hL1 := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  have hL3 : MemScaledHenselizationForLargeExponents S := CodimOne.CurvesInputs.memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS hL1
  have hL4 : ScaledHenselizationPassesDown S := CodimOne.CurvesInputs.scaledHenselizationPassesDown_of_coefficientFieldLifts hS hL1
  obtain ⟨C, hCΓ, hC0, hCC0, hCw⟩ := exists_mem_divisibleValueGroup_ge_w_X_mul_nonneg hS hL1 scaled hscaled C0
  let mp : Finset E := Mon ∪ nd ∪ Finset.univ.image sI
  let F : Finset E := genA ∪ mp.image (fun s => s / S.residueEvalInv (S.residueEval s)) ∪ scaled.image (fun h => S.liftedMonomial C * h) ∪ extra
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
    rcases hh with ((hh | ⟨s, hs, rfl⟩) | ⟨g, hg, rfl⟩) | hh
    · have hA : h ∈ S.affineRing := hgenA.1 hh
      exact ⟨O_le_Osh_of_isStandardRings hS (A_le_O_of_isStandardRings hS hA), hS.residueValuation_nonneg_of_mem_affineRing h hA⟩
    · exact div_up_ev_mem_Osh_w_nonneg hS hL1 (mem_Osh_of_memRingOutsidePrime hS (hmp s hs)) (ev_ne_zero_of_memRingOutsidePrime hS (hmp s hs))
    · exact ⟨S.strictHenselization.mul_mem (X_mem_Osh_and_ev_X_eq_xpow hS hL1 hCΓ).1 (hscaled g hg), hCw g hg⟩
    · exact hextra h hh
  have hlistF : ∀ {Mx : ℕ} {M0 : ℝ} {S0 : Finset Ω},
      ∀ h ∈ (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, chosenLeadingCoeff S, Mx⟩ : TowerChartList S).requiredList, h ∈ F := by
    intro Mx M0 S0 h hh
    simp only [TowerChartList.requiredList, TowerChartList.unscaledList, TowerChartList.monomialsPlus, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Set.mem_range] at hh
    simp only [F, mp, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hh with (hh | ⟨s, hs, rfl⟩) | ⟨g, hg, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hh))
    · refine Or.inl (Or.inl (Or.inr ⟨s, ?_, rfl⟩))
      rcases hs with (hs | hs) | ⟨i, rfl⟩
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (Or.inr ⟨g, hg, rfl⟩)
  have hextraF : ∀ h ∈ extra, h ∈ F := fun h hh => Finset.mem_union_right _ hh
  obtain ⟨M0, hM0Γ, hM00, hM0⟩ := exists_divisibleValueGroup_bound_mem_valuationRingScaledHenselization hL3 F hFmem
  obtain ⟨S0, hS0O, hS0⟩ := exists_finset_normLeOneIn_of_scaledHenselizationPassesDown hL4 hM0Γ F (fun h hh => hM0 h hh _ fun _ => ⟨hM0Γ, le_rfl⟩)
  obtain ⟨Mx, hMx0, hMx⟩ := exists_pos_nat_forall_lt_mul (∑ j, |addValReal (S.frame.valueCoord j)|) Pos (fun γ hγ => (hPos γ hγ).2)
  refine ⟨C, M0, S0, Mx, hCC0, ?_, fun h hh => ⟨fun M hM => hM0 h (hextraF h hh) M hM,
    fun Bq hBq hsub => hS0 h (hextraF h hh) Bq hBq hsub⟩⟩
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
      towerDenominator_spec := chosenLeadingCoeff_mem_adjoin S
      monomialValuationBound_spec := ⟨hMx0, hMx⟩ }

end Foliation.AllRanks.Local.TerminalCase
