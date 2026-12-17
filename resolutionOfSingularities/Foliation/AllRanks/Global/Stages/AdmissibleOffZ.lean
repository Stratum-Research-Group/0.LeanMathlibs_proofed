import Foliation.AllRanks.Global.Stages.AdmissibleOffZCore

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isEtaleChart_of_isEtaleChart_lastStage {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {Y : Model k K} {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {S : ResolutionSequence k E K}
    {sys : ℕ → StageSystem K CS n} (hch : IsStageChain K P F X π Y S sys) {B : Subalgebra k E}
    (hB : IsEtaleChart K ((sys S.length).charts K) B) : IsEtaleChart K (S.charts S.length) B := by
  rcases Nat.eq_zero_or_pos S.length with h0 | hpos
  · rw [h0] at hB ⊢
    rw [hch.2.1]
    obtain ⟨hini, -⟩ := hch.2.2.1
    obtain ⟨h1, h2, h3⟩ := hB
    refine ⟨h1, h2, fun Q hQ => ?_⟩
    obtain ⟨c, σ, B'', Q'', hQ'', hBB, hσ, hN, htr, he1, he2⟩ := h3 Q hQ
    refine ⟨(sys 0).pair c, σ, B'', Q'', hQ'', hBB, ?_, hN, htr, he1, ?_⟩
    · have : (sys 0).chart K c = CS.chart ((sys 0).pair c) := hini c
      show autImage K σ (CS.chart ((sys 0).pair c)) ≤ B''
      rw [← this]; exact hσ
    · have : (sys 0).chart K c = CS.chart ((sys 0).pair c) := hini c
      show IsEtaleOverAt (autImage K σ (CS.chart ((sys 0).pair c))) B'' (idealSet Q'')
      rw [← this]; exact he2
  · rw [hch.2.2.2.2.1 S.length hpos le_rfl]; exact hB

theorem fixedSubalgebra_bot (K : IntermediateField k E) (B : Subalgebra k E) : fixedSubalgebra K B ⊥ = B := by
  unfold fixedSubalgebra
  rw [IntermediateField.fixedField_bot]
  ext y
  simp

theorem autImage_one_eq_self (K : IntermediateField k E) (B : Subalgebra k E) : autImage K 1 B = B := by
  ext y
  simp [autImage, Subalgebra.mem_map]

theorem lastStageAdmissibleOffZ_goodPP1 : LastStageAdmissibleOffZ (k := k) (E := E) goodFnOfIsGood := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hgood x hx hoff
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hsys := hch.2.2.2.1 S.length le_rfl
  obtain ⟨-, hXv, hπ, -, -, -, -, -, -, -⟩ := id hcov
  obtain ⟨a, Q, hQ, hlo⟩ := hsys.2.1.2 x hx
  have hEtC := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  obtain ⟨W, hWm, hYW⟩ := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, -, hWJ, -⟩ := hWm
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).1
  have hCX := exists_liesOver_base_of_isOpenIn_model (exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl) ((sys S.length).chart K a)
    (fun Q' hQ' => hsys.2.1.1 a Q' hQ')
  have hoffQ : PrimeOffZ K X π ((sys S.length).chart K a) Q := primeOffZ_of_liesOverPoint K hlo hoff
  obtain ⟨Bx, hEtBx, huniq, hEOC, hadm, hgd⟩ :=
    exists_admissible_localization_offZ K hKE F X π hXv hπ (S.coarseSpace S.length) W hWv hYW.1 ((sys S.length).charts K) ((sys S.length).chart K a) hEtC hCX x hx Q hQ
      hlo (hsys.2.2.1 a Q hQ hoffQ) (hgood a Q hQ)
  refine ⟨Bx, ⊥, isEtaleChart_of_isEtaleChart_lastStage hch hEtBx, fun σ hσ => ?_, huniq, ?_, ?_, hgd⟩
  · rw [Subgroup.mem_bot] at hσ; subst hσ; exact autImage_one_eq_self K Bx
  · rw [fixedSubalgebra_bot]; exact hEOC
  · rw [fixedSubalgebra_bot]; exact hadm

theorem finalPointsHaveGoodEtaleCharts_goodPP1_of_lastStageAdmissibleOnZ (hZ : LastStageAdmissibleOnZ (k := k) (E := E) goodFnOfIsGood) :
    FinalPointsHaveGoodEtaleCharts (k := k) (E := E) goodFnOfIsGood :=
  finalPointsHaveGoodEtaleCharts_of_lastStageAdmissibleOffZ_of_onZ _ lastStageAdmissibleOffZ_goodPP1 hZ

end Foliation.AllRanks.Global.Stages
