import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SeriesPoleScaledCoefficients
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_lt_one_iff {y : Ω} : normValuation Ω y < 1 ↔ ‖y‖ < 1 := by
  show ‖y‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe]
  simp

theorem normValuation_le_iff {y : Ω} {ε : ℝ≥0} : normValuation Ω y ≤ ε ↔ ‖y‖ ≤ ε := by
  show ‖y‖₊ ≤ ε ↔ _
  rw [← NNReal.coe_le_coe]
  simp

theorem exists_algHom_update_monomialCoordinate [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (C : MonomialChart (normValuation Ω) L)
    (i : Fin C.r) (ρ : Ω) (hρ : ‖ρ‖ < 1) :
    ∃ Q : C.R →ₐ[k] Ω, (∀ j, Q (coordsInChart C j) = if j = Sum.inl i then ρ else C.coordinates j) ∧ ∀ f : C.R, ‖Q f - f‖ < 1 := by
  classical
  have hP := Charts.TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw
  have hcent : Charts.IsCentred (normValuation Ω) C C.R.val := fun f => ⟨C.valuation_le_one f.2, id⟩
  let T : C.CoordinateIndex → Ω := fun j => if j = Sum.inl i then ρ else C.coordinates j
  obtain ⟨Q, ⟨hQt, hQ⟩, -⟩ := hP L C Ω (normValuation Ω) C.R.val hcent T (by
    intro j f hf
    simp only [T, Subalgebra.coe_val]
    split_ifs with h
    · subst h
      rw [hf]
      refine normValuation_lt_one_iff.2 ?_
      have hx : ‖C.coordinates (Sum.inl i)‖ < 1 := normValuation_lt_one_iff.1 (C.x_mem i).2
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hρ (by rw [norm_neg]; exact hx))
    · rw [hf, sub_self, map_zero]
      exact zero_lt_one)
  exact ⟨Q, fun j => hQt j (coordsInChart C j) rfl, fun f => normValuation_lt_one_iff.1 (hQ f)⟩

theorem norm_sub_lt_one_of_norm_sub_lt_one_of_norm_sub_lt_one {Q Q' : Ω} {f : Ω} (h1 : ‖Q - f‖ < 1) (h2 : ‖Q' - f‖ < 1) : ‖Q - Q'‖ < 1 := by
  have e : Q - Q' = (Q - f) + -(Q' - f) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rw [norm_neg]; exact h2))

theorem scaledCoeff_div_monomialCoordinate_mem [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (C : MonomialChart (normValuation Ω) L) {N : ℕ}
    {a : Fin N → Ω} (j : Fin N) (hGa : IsGaussTuple (normValuation Ω) L.val a 1) {z : Ω} (hz : z ∈ C.R) (hz1 : ‖z‖ < 1)
    {d : ℕ → Ω} {s : Ω} (hd : ∀ e, d e ∈ C.R) (hsum : HasSum (fun e => d e * (z * a j) ^ e) s)
    (htail : ∀ E, (s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E ∈
      localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (i : Fin C.r) {ν : Ω} (hν : ν ∈ C.R)
    (hQν : ∀ Q : C.R →ₐ[k] Ω, (∀ l, Q (coordsInChart C (Sum.inl l)) ≠ 0) → Q ⟨ν, hν⟩ ≠ 0)
    (hF : s / (ν * C.x i) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hg : ∀ e, z ^ e * d e / ν ∈ C.R) (e : ℕ) : z ^ e * d e / (ν * C.x i) ∈ C.R := by
  classical
  have hw := normValuation_algebraMap_eq_one_of_largeField hB
  obtain ⟨θ, G, hstd⟩ := ((Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) L C).2
  set h : C.R := ⟨z ^ e * d e / ν, hg e⟩ with hhdef
  obtain ⟨Q0, hQ0t, hQ0⟩ := exists_algHom_update_monomialCoordinate hw C i 0 (by simp)
  have hxi1 : ‖C.x i‖ < 1 := normValuation_lt_one_iff.1 (C.x_mem i).2
  have hxi0 : C.x i ≠ 0 := MonomialElements.monomialCoordinates_ne_zero C i
  have hbound : ∀ n : ℕ, ‖Q0 h‖ ≤ ‖C.x i‖ ^ (n + 1) := by
    intro n
    set ρ := C.x i ^ (n + 1) with hρdef
    have hρ : ‖ρ‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hxi1 (Nat.succ_ne_zero n)
    have hρ0 : ρ ≠ 0 := pow_ne_zero _ hxi0
    obtain ⟨Qρ, hQρt, hQρ⟩ := exists_algHom_update_monomialCoordinate hw C i ρ hρ
    have hQx : ∀ l, Qρ (coordsInChart C (Sum.inl l)) ≠ 0 := fun l => by
      rw [hQρt]
      split_ifs
      · exact hρ0
      · exact MonomialElements.monomialCoordinates_ne_zero C l
    have hQρx : Qρ ⟨C.x i, (C.x_mem i).1⟩ = ρ := by
      have := hQρt (Sum.inl i)
      rw [if_pos rfl] at this
      exact this
    have hmi := norm_map_scaledCoeff_le_norm_map hB C j hGa hz hz1 hd hsum htail hν (C.x_mem i).1 hF hg Qρ hQρ (hQν Qρ hQx)
      (by rw [hQρx]; exact hρ0) e
    rw [hQρx] at hmi
    have hP1 : ∀ f, normValuation Ω (Qρ f) ≤ 1 := fun f => by
      have := norm_le_one_of_norm_sub_lt_one (ScaledCoeffsInChartIffBall.norm_le_one_of_mem_localRing C f.2) (hQρ f)
      exact (normValuation_le_iff (ε := 1)).2 (by simpa using this)
    have hQP : ∀ f, normValuation Ω (Q0 f - Qρ f) < 1 := fun f => normValuation_lt_one_iff.2 (norm_sub_lt_one_of_norm_sub_lt_one_of_norm_sub_lt_one (hQ0 f) (hQρ f))
    have ht : ∀ jj, normValuation Ω (Q0 (coordsInChart C jj) - Qρ (coordsInChart C jj)) ≤ ‖ρ‖₊ := fun jj => by
      rw [hQ0t, hQρt]
      split_ifs
      · rw [zero_sub]
        show ‖-ρ‖₊ ≤ ‖ρ‖₊
        rw [nnnorm_neg]
      · rw [sub_self, map_zero]
        exact zero_le
    have hlip := sub_le_of_coordsInChart_sub_le (normValuation Ω) Qρ Q0 hstd hP1 hQP ‖ρ‖₊ ht h
    have hlip' : ‖Q0 h - Qρ h‖ ≤ ‖ρ‖ := by
      have := (normValuation_le_iff (ε := ‖ρ‖₊)).1 hlip
      simpa using this
    have e2 : Q0 h = Qρ h + (Q0 h - Qρ h) := by ring
    rw [e2, ← norm_pow]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmi hlip')
  have hQ0h : Q0 h = 0 := by
    by_contra hne
    have hpos : 0 < ‖Q0 h‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hxi1
    have h1 := hbound n
    have h2 : ‖C.x i‖ ^ (n + 1) ≤ ‖C.x i‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hxi1.le (Nat.le_succ n)
    linarith
  have hI := mem_coordIdeal_of_map_coordsUpdateZero_eq_zero (Charts.TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (Charts.TrivialOnBase.coordinateIdealsPrime_of_isTrivialOnBase hw) C i Q0 (fun jj => by
    rw [hQ0t]
    unfold coordsUpdateZero
    split_ifs <;> rfl) h hQ0h
  obtain ⟨c, hc⟩ := mem_coordIdeal_iff.1 hI
  have hcv : z ^ e * d e / ν = c * C.x i := congrArg Subtype.val hc
  rw [← div_div, hcv, mul_div_cancel_right₀ _ hxi0]
  exact c.2

end Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
