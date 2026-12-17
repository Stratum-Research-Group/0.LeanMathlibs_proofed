import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts
import Foliation.CodimOne.CurvesInputs.CurvesLemmasWhenSharpRingIsO
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem coefficientFieldLifts_of_toIsStandardRings {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) : CoefficientFieldLifts S :=
  coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent (CodimOne.CurvesInputs.isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)

theorem ev_ne_zero_of_memRingOutsidePrime {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {s : E} (hs : MemRingOutsidePrime S s) : S.residueEval s ≠ 0 := by
  obtain ⟨a, rfl, ha⟩ := hs
  exact ev_ne_zero_of_not_mem_centrePrime hS a ha

theorem mem_Osh_of_memRingOutsidePrime {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) {s : E} (hs : MemRingOutsidePrime S s) : s ∈ S.strictHenselization := by
  obtain ⟨a, rfl, -⟩ := hs
  exact O_le_Osh_of_isStandardRings hS (A_le_O_of_isStandardRings hS a.2)

theorem exists_pos_nat_forall_lt_mul (B : ℝ) (Pos : Finset ℝ) (hP : ∀ γ ∈ Pos, 0 < γ) :
    ∃ Mx : ℕ, 0 < Mx ∧ ∀ γ ∈ Pos, B < (Mx : ℝ) * γ := by
  classical
  refine ⟨(∑ γ ∈ Pos, ⌈B / γ⌉₊) + 1, Nat.succ_pos _, fun γ hγ => ?_⟩
  have hγ0 := hP γ hγ
  have h1 : B / γ ≤ (⌈B / γ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈B / γ⌉₊ : ℝ) ≤ ((∑ γ' ∈ Pos, ⌈B / γ'⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := fun γ' => ⌈B / γ'⌉₊) (fun _ _ => Nat.zero_le _) hγ
  have h3 : B ≤ ((∑ γ' ∈ Pos, ⌈B / γ'⌉₊ : ℕ) : ℝ) * γ := by
    rw [div_le_iff₀ hγ0] at h1
    nlinarith
  push_cast at h3 ⊢
  nlinarith

theorem exists_towerChartList_isValid : TowerChartListChoicesExist (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S hSG Mon Pos Div genA nd sI g1 dco scaled hMon hPos hDiv hgenA hnd hsI hg1 hdco hscaled
  have hS := hSG.toIsStandardRings
  have hL1 := coefficientFieldLifts_of_toIsStandardRings hS
  have hL3 : MemScaledHenselizationForLargeExponents S := CodimOne.CurvesInputs.memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS hL1
  have hL4 : ScaledHenselizationPassesDown S := CodimOne.CurvesInputs.scaledHenselizationPassesDown_of_coefficientFieldLifts hS hL1

  obtain ⟨C, hCΓ, hC0, hCw⟩ := exists_divisibleValueGroup_w_X_mul_nonneg hS hL1 scaled hscaled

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
  refine ⟨C, M0, S0, Dn, Mx, ?_⟩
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

end Foliation.AllRanks.Local.RuleLists
