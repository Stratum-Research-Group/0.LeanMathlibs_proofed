import Desingularization.LogResolution.StableChartRefinement.GroupLawData
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_dominating_chart_isHenselianLetterExtension [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) (hg : IsLeadingTermTrivial k Ω Θ ∧ IsLeadingTermTrivial k Ω Θi)
    (hgr : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) (Cb : ValuationChart (normValuation Ω) K) (hCbG : Cb.IsCenterOfFiniteType κg) (lo : ℝ≥0) (hlo : lo < 1) (P : K → ValuationChart (normValuation Ω) K → Prop)
    (hP : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → EventuallyOnCharts κg (P ν)) (Ψ : K → Finset Ω)
    (hΨ : ∀ ν : K, (ν : Ω) ≠ 0 → ∀ ψ ∈ Ψ ν, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ (ν : K) (C : ValuationChart (normValuation Ω) K) (hν : ν ∈ centerSubring C)
      (T : Bool → (MvPolynomial (Fin e) (centerSubring C) →+* Ω) → (centerSubring Cb →+* Ω)),
      lo < ‖(ν : Ω)‖₊ ∧ ‖(ν : Ω)‖₊ < 1 ∧ Cb.IsDominatedBy C ∧ P ν C ∧ (∀ ψ ∈ Ψ ν, C.IsAdaptedMonomial ψ) ∧ C.IsAdaptedMonomial (ν : Ω) ∧
      ∀ b, IsHenselianLetterExtension (if b then Θ else Θi) Cb C ⟨ν, hν⟩ (T b) := by
  classical
  obtain ⟨r1, hr1, H1⟩ := hHE κg hB K hV hE e Θ hg.1 hgr.1 hF Cb hCbG
  obtain ⟨r2, hr2, H2⟩ := hHE κg hB K hV hE e Θi hg.2 hgr.2 hF Cb hCbG
  obtain ⟨r, hrK, hlt, hr1'⟩ := hdense (max lo (max r1 r2)) 1 (max_lt hlo (max_lt hr1 hr2)) le_rfl
  set ν : K := ⟨r, hrK⟩ with hνdef
  have hν1 : ‖(ν : Ω)‖₊ < 1 := hr1'
  have hν0 : (ν : Ω) ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hlt)
  have hlo' : lo < ‖(ν : Ω)‖₊ := lt_of_le_of_lt (le_max_left _ _) hlt
  obtain ⟨C01, g1, h1⟩ := H1 ν (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt) hν1
  obtain ⟨C02, g2, h2⟩ := H2 ν (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt) hν1
  have hEv := eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy Cb hCbG) (eventuallyOnCharts_and hO hE (hP ν hν1) (eventuallyOnCharts_and hO hE
    (⟨C01, isCenterOfFiniteType_of_isDominatedBy hCbG g1, h1⟩ : EventuallyOnCharts κg _) (⟨C02, isCenterOfFiniteType_of_isDominatedBy hCbG g2, h2⟩ : EventuallyOnCharts κg _)))
  obtain ⟨C, ⟨hCb, hPC, hT1, hT2⟩, hS⟩ := exists_of_eventuallyOnCharts_adapted hE hEv (insert (ν : Ω) (Ψ ν)) (by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨ν.2, hν0⟩
    · exact hΨ ν hν0 ψ hψ)
  have hSν : C.IsAdaptedMonomial (ν : Ω) := hS _ (Finset.mem_insert_self _ _)
  obtain ⟨hν, T1, hT1'⟩ := hT1 hSν
  obtain ⟨hν', T2, hT2'⟩ := hT2 hSν
  refine ⟨ν, C, hν, fun b => if b then T1 else T2, hlo', hν1, hCb, hPC,
    fun ψ hψ => hS ψ (Finset.mem_insert_of_mem hψ), hSν, fun b => ?_⟩
  cases b
  · exact hT2'
  · exact hT1'

end DominatingCharts
end Desingularization.LogResolution.PushedBall
