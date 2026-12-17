import Desingularization.SemistableReduction.StableCharts.GroupLaw
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_chart_isMonomialActionExtension (hB : LargeField k Ω) (hHE : ExistsLetterExtension k Ω) (hO : LocalMonomializationSingleModelAndDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hE : HasLocalMonomialization (normValuation Ω) K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    {e : ℕ} (Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e) (hg : IsGradedTrivial k Ω Θ ∧ IsGradedTrivial k Ω Θi)
    (Cb : MonomialChart (normValuation Ω) K) (lo : ℝ≥0) (hlo : lo < 1) (P : K → MonomialChart (normValuation Ω) K → Prop)
    (hP : ∀ ν : K, ‖(ν : Ω)‖₊ < 1 → Eventually (P ν)) (Ψ : K → Finset Ω)
    (hΨ : ∀ ν : K, (ν : Ω) ≠ 0 → ∀ ψ ∈ Ψ ν, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ (ν : K) (C : MonomialChart (normValuation Ω) K) (hν : ν ∈ chartSubring C)
      (T : Bool → (MvPolynomial (Fin e) (chartSubring C) →+* Ω) → (chartSubring Cb →+* Ω)),
      lo < ‖(ν : Ω)‖₊ ∧ ‖(ν : Ω)‖₊ < 1 ∧ Cb.IsDominatedBy C ∧ P ν C ∧ (∀ ψ ∈ Ψ ν, C.IsAdaptedMonomial ψ) ∧ C.IsAdaptedMonomial (ν : Ω) ∧
      ∀ b, IsMonomialActionExtension (if b then Θ else Θi) Cb C ⟨ν, hν⟩ (T b) := by
  classical
  obtain ⟨r1, hr1, H1⟩ := hHE hB K hV hE e Θ hg.1 Cb
  obtain ⟨r2, hr2, H2⟩ := hHE hB K hV hE e Θi hg.2 Cb
  obtain ⟨r, hrK, hlt, hr1'⟩ := hdense (max lo (max r1 r2)) 1 (max_lt hlo (max_lt hr1 hr2)) le_rfl
  set ν : K := ⟨r, hrK⟩ with hνdef
  have hν1 : ‖(ν : Ω)‖₊ < 1 := hr1'
  have hν0 : (ν : Ω) ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hlt)
  have hlo' : lo < ‖(ν : Ω)‖₊ := lt_of_le_of_lt (le_max_left _ _) hlt
  obtain ⟨C01, -, h1⟩ := H1 ν (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt) hν1
  obtain ⟨C02, -, h2⟩ := H2 ν (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt) hν1
  have hEv := eventually_and hO hE (eventually_isDominatedBy Cb) (eventually_and hO hE (hP ν hν1) (eventually_and hO hE
    (⟨C01, h1⟩ : Eventually _) (⟨C02, h2⟩ : Eventually _)))
  obtain ⟨C, ⟨hCb, hPC, hT1, hT2⟩, hS⟩ := exists_isAdaptedMonomial_of_eventually hE hEv (insert (ν : Ω) (Ψ ν)) (by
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
end Desingularization.SemistableReduction.FormalFlows
