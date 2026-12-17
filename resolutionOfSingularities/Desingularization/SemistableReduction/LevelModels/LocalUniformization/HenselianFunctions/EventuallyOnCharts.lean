import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def EventuallyOnCharts {K : IntermediateField k Ω} (P : ValuationChart (normValuation Ω) K → Prop) : Prop :=
  ∃ C₀ : ValuationChart (normValuation Ω) K, ∀ D, C₀.IsRefinedBy D → P D

theorem eventuallyOnCharts_isRefinedBy {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) : EventuallyOnCharts (fun D => C.IsRefinedBy D) :=
  ⟨C, fun _ h => h⟩

theorem eventuallyOnCharts_mono {K : IntermediateField k Ω} {P Q : ValuationChart (normValuation Ω) K → Prop} (h : EventuallyOnCharts P)
    (hPQ : ∀ D, P D → Q D) : EventuallyOnCharts Q := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun D hD => hPQ D (hC D hD)⟩

theorem eventuallyOnCharts_and (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    {P Q : ValuationChart (normValuation Ω) K → Prop} (hP : EventuallyOnCharts P) (hQ : EventuallyOnCharts Q) : EventuallyOnCharts (fun D => P D ∧ Q D) := by
  obtain ⟨C₁, h₁⟩ := hP
  obtain ⟨C₂, h₂⟩ := hQ
  obtain ⟨C, h1, h2⟩ := exists_common_refinement hO hE C₁ C₂
  exact ⟨C, fun D hD => ⟨h₁ D (h1.trans hD), h₂ D (h2.trans hD)⟩⟩

theorem eventuallyOnCharts_forall_fintype (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) {ι : Type*} [Fintype ι] {P : ι → ValuationChart (normValuation Ω) K → Prop}
    (h : ∀ i, EventuallyOnCharts (P i)) : EventuallyOnCharts (fun D => ∀ i, P i D) := by
  choose Cs hCs using h
  obtain ⟨C', -, hC'⟩ := exists_common_refinement_finset hO hE Finset.univ Cs C
  exact ⟨C', fun D hD i => hCs i D ((hC' i (Finset.mem_univ _)).trans hD)⟩

theorem exists_isAdaptedMonomial_of_eventuallyOnCharts {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K) {P : ValuationChart (normValuation Ω) K → Prop}
    (hP : EventuallyOnCharts P) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ D, P D ∧ ∀ ψ ∈ Ψ, D.IsAdaptedMonomial ψ := by
  obtain ⟨C₀, h⟩ := hP
  obtain ⟨D, hD, hS⟩ := exists_refinement_isAdaptedMonomial hE C₀ Ψ hΨ
  exact ⟨D, h D hD, hS⟩

theorem map_mem_localHenselization_of_generators (hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hP1 : ExistsProductChart k Ω) {K : IntermediateField k Ω}
    {N : ℕ} {a : Fin N → Ω} (ha : IsGaussTuple (normValuation Ω) K.val a 1) (D : ValuationChart (normValuation Ω) K) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (C' : ValuationChart (normValuation Ω) K) (s : Finset Ω)
    (hB : C'.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (s : Set Ω)))
    (hs : ∀ z ∈ s, g z ∈ localHenselization (normValuation Ω) (productChartRing D a)) : ∀ f ∈ C'.R, g f ∈ localHenselization (normValuation Ω) (productChartRing D a) := by
  obtain ⟨D', hD'R, -⟩ := hP1 K D N a ha
  obtain ⟨⟨S, hS, -, -, hinv⟩, -⟩ := hL (adjoinParams K a) D'
  rw [hD'R] at hS
  have hsub : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (s : Set Ω) ≤
      S.comap ((g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :=
    Algebra.adjoin_le (fun z hz => by
      show g z ∈ S
      rw [← SetLike.mem_coe, hS]
      exact hs z hz)
  intro f hf
  rw [hB] at hf
  obtain ⟨p, hp, q, hq, hq1, rfl⟩ := hf
  have h1 : g p ∈ S := hsub hp
  have h2 : g q ∈ S := hsub hq
  have h3 : normValuation Ω (g q) = 1 := by
    have : ‖g q‖₊ = ‖q‖₊ := Subtype.ext (hg q)
    change ‖g q‖₊ = 1
    rw [this]
    exact hq1
  rw [map_div₀, ← hS, SetLike.mem_coe, div_eq_mul_inv]
  exact S.mul_mem h1 (hinv _ h2 h3)

theorem mem_and_norm_le_one_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (hB : IsAffineModel (normValuation Ω) K B) {z : Ω} (hz : z ∈ B) : z ∈ K ∧ ‖z‖ ≤ 1 :=
  ⟨(hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, (div_one z).symm⟩, hB.2.1 z hz⟩

theorem eventuallyOnCharts_map_mem_localHenselization (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) (hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hP1 : ExistsProductChart k Ω)
    (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω))
    {K : IntermediateField k Ω} (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hE : HasMonomialLocalUniformization (normValuation Ω) K) {N : ℕ}
    {a : Fin N → Ω} (ha : IsGaussTuple (normValuation Ω) K.val a 1) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hgK : ∀ f ∈ K, g f ∈ henselization (normValuation Ω) (adjoinParams K a)) (C' : ValuationChart (normValuation Ω) K) :
    EventuallyOnCharts (fun D : ValuationChart (normValuation Ω) K => ∀ f ∈ C'.R, g f ∈ localHenselization (normValuation Ω) (productChartRing D a)) := by
  obtain ⟨B, hB, hR⟩ := C'.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨s, hs⟩ := hB.1
  have hsB : ∀ z ∈ s, z ∈ B := fun z hz => hs ▸ Algebra.subset_adjoin hz
  have h : ∀ z : s, EventuallyOnCharts (fun D : ValuationChart (normValuation Ω) K => g z ∈ localHenselization (normValuation Ω) (productChartRing D a)) := fun z => by
    have hz := mem_and_norm_le_one_of_isAffineModel hB (hsB z z.2)
    obtain ⟨C₀, -, h⟩ := hMemLocalHenselizationEventually K hV hE N a ha (g z) (hgK z hz.1) (by rw [hg]; exact hz.2) C'
    exact ⟨C₀, h⟩
  refine eventuallyOnCharts_mono (eventuallyOnCharts_forall_fintype hO hE C' h) fun D hD =>
    map_mem_localHenselization_of_generators hL hP1 ha D g hg C' s (by rw [hR, hs]) ?_
  intro z hz
  exact hD ⟨z, hz⟩

theorem eventuallyOnCharts_mem_localHenselization (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) {K : IntermediateField k Ω} (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K))
    (hE : HasMonomialLocalUniformization (normValuation Ω) K) (C : ValuationChart (normValuation Ω) K) {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) K.val b 1) {z : Ω}
    (hz : z ∈ henselization (normValuation Ω) (adjoinParams K b)) (hz1 : ‖z‖ ≤ 1) :
    EventuallyOnCharts (fun D : ValuationChart (normValuation Ω) K => z ∈ localHenselization (normValuation Ω) (productChartRing D b)) := by
  obtain ⟨C₀, -, h⟩ := hMemLocalHenselizationEventually K hV hE N b hb z hz hz1 C
  exact ⟨C₀, h⟩

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
