import Foliation.Curves.Local.Derivations.BlockEvaluationMaps
import Foliation.Curves.Local.Derivations.NegLogNormBasic

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_xpow_eq_exp (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have hv := hF.addValReal_valuePow γ hγ
  have hne := hF.valuePow_ne_zero γ hγ
  unfold addValReal at hv
  have e : Real.log ‖F.valuePow γ‖ = -γ := by linarith
  rw [← e, Real.exp_log (norm_pos_iff.mpr hne)]

theorem xpow_mem_normLeOneIn (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} (hL : frameFieldAlgClosure F ≤ L) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) (h0 : 0 ≤ γ) : F.valuePow γ ∈ normLeOneIn L :=
  ⟨hL (xpow_mem_frameFieldAlgClosure hF hγ), by rw [norm_xpow_eq_exp hF hγ]; exact Real.exp_le_one_iff.mpr (by linarith)⟩

theorem exists_fine_blockEvaluation_xpow_mul (hs : IsStandardFramedSetup K F) (hL4 : FiniteSetInBlockRingOfFine K F) (hL4p : BlockRingHenselisationAndEvaluation K F) :
    ∀ (L : IntermediateField k Ω), IsBaseField F L → ∀ {q : ℕ} (y : Fin q → Ω), IsBreadthBlock K L y →
    ∀ h ∈ relAlgClosureAdjoin L (Set.range y), ∀ C : ℝ, C ∈ divisibleValueGroup K → 0 ≤ C → (h ≠ 0 → -addValReal h ≤ C) →
      ∃ g0 : ℝ, 0 < g0 ∧ ∃ rho0 : ℝ, ∀ d : BlockData Ω q, IsBlockData K L y d → IsFineForThresholds L y d g0 rho0 →
        F.valuePow C * h ∈ blockHenselization F L y d ∧
        F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h) ∈ L ∧
        ((-C : ℝ) : EReal) ≤ addVal (F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h)) ∧
        ∀ C' : ℝ, C' ∈ divisibleValueGroup K → 0 ≤ C' → F.valuePow C' * h ∈ blockHenselization F L y d →
          F.valuePow (-C') * blockEvaluation F L y d (F.valuePow C' * h) =
            F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h) := by
  intro L hL q y hy h hh C hC hC0 hCh
  have hF := hs.2
  have hL0 : frameFieldAlgClosure F ≤ L := hL.2.1
  have hLL' : L ≤ relAlgClosureAdjoin L (Set.range y) := le_relAlgClosureAdjoin _ _
  have hw : F.valuePow C * h ∈ normLeOneIn (relAlgClosureAdjoin L (Set.range y)) := by
    refine ⟨(relAlgClosureAdjoin L (Set.range y)).mul_mem (hLL' (hL0 (xpow_mem_frameFieldAlgClosure hF hC))) hh, ?_⟩
    rw [norm_mul, norm_xpow_eq_exp hF hC]
    by_cases h0 : h = 0
    · simp [h0]
    have hle := hCh h0
    unfold addValReal at hle
    have hp : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have : ‖h‖ ≤ Real.exp C := by
      rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-C) * ‖h‖ ≤ Real.exp (-C) * Real.exp C :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨g0, hg0, rho0, hS⟩ := hL4 L hL y hy {F.valuePow C * h} (by simpa using hw)
  refine ⟨g0, hg0, rho0, fun d hd hfine => ?_⟩
  have hwA : F.valuePow C * h ∈ blockHenselization F L y d := hS d hd hfine (by simp)
  obtain ⟨-, -, -, -, hev, -⟩ := hL4p L hL y hy d hd
  have hOLA : normLeOneIn L ⊆ blockHenselization F L y d := fun a ha => subset_henselizationIn' _ (Or.inl ha)
  have hnegC : -C ∈ divisibleValueGroup K := (divisibleValueGroup K).neg_mem hC
  refine ⟨hwA, L.mul_mem (hL0 (xpow_mem_frameFieldAlgClosure hF hnegC)) (hev.1 _ hwA).1, ?_, ?_⟩
  · rw [nu_mul', nu_of_ne (hF.valuePow_ne_zero _ hnegC), hF.addValReal_valuePow _ hnegC]
    have h0 : ((0 : ℝ) : EReal) ≤ addVal (blockEvaluation F L y d (F.valuePow C * h)) := by
      rw [coe_le_nu_iff', neg_zero, Real.exp_zero]; exact (hev.1 _ hwA).2
    exact le_add_of_nonneg_right (by simpa using h0)
  · intro C' hC' hC'0 hwA'
    have hx' : F.valuePow C' ∈ normLeOneIn L := xpow_mem_normLeOneIn hF hL0 hC' hC'0
    have hx : F.valuePow C ∈ normLeOneIn L := xpow_mem_normLeOneIn hF hL0 hC hC0
    have e1 : blockEvaluation F L y d (F.valuePow C' * (F.valuePow C * h)) =
        F.valuePow C' * blockEvaluation F L y d (F.valuePow C * h) := by
      rw [(hev.2.2.2.1 _ (hOLA hx') _ hwA).2, hev.2.1 _ hx' (hOLA hx')]
    have e2 : blockEvaluation F L y d (F.valuePow C * (F.valuePow C' * h)) =
        F.valuePow C * blockEvaluation F L y d (F.valuePow C' * h) := by
      rw [(hev.2.2.2.1 _ (hOLA hx) _ hwA').2, hev.2.1 _ hx (hOLA hx)]
    have e3 : F.valuePow C' * (F.valuePow C * h) = F.valuePow C * (F.valuePow C' * h) := by ring
    rw [e3, e2] at e1
    have hxC := hF.valuePow_ne_zero C hC
    have hxC' := hF.valuePow_ne_zero C' hC'
    rw [xpow_neg hF hC, xpow_neg hF hC']
    generalize blockEvaluation F L y d (F.valuePow C' * h) = A' at e1 ⊢
    generalize blockEvaluation F L y d (F.valuePow C * h) = A at e1 ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hxC', mul_left_comm, eq_inv_mul_iff_mul_eq₀ hxC]
    exact e1

end Foliation.Curves.Local.Derivations
