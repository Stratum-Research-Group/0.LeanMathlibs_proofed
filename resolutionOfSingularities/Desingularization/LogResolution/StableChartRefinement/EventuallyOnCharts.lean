import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def EventuallyOnCharts (κg : Subfield Ω) {K : IntermediateField k Ω} (P : ValuationChart (normValuation Ω) K → Prop) : Prop :=
  ∃ C₀ : ValuationChart (normValuation Ω) K, C₀.IsCenterOfFiniteType κg ∧ ∀ D, C₀.IsDominatedBy D → P D

theorem eventuallyOnCharts_isDominatedBy {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) : EventuallyOnCharts κg (fun D => C.IsDominatedBy D) :=
  ⟨C, hC, fun _ h => h⟩

theorem eventuallyOnCharts_mono {K : IntermediateField k Ω} {P Q : ValuationChart (normValuation Ω) K → Prop} (h : EventuallyOnCharts κg P) (hPQ : ∀ D, P D → Q D) :
    EventuallyOnCharts κg Q := by
  obtain ⟨C, hG, hC⟩ := h
  exact ⟨C, hG, fun D hD => hPQ D (hC D hD)⟩

theorem eventuallyOnCharts_and (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    {P Q : ValuationChart (normValuation Ω) K → Prop} (hP : EventuallyOnCharts κg P) (hQ : EventuallyOnCharts κg Q) : EventuallyOnCharts κg (fun D => P D ∧ Q D) := by
  obtain ⟨C₁, g₁, h₁⟩ := hP
  obtain ⟨C₂, g₂, h₂⟩ := hQ
  obtain ⟨C, h0, h1, h2⟩ := exists_dominating_pair hO hE C₁ C₂ g₁ g₂
  exact ⟨C, h0, fun D hD => ⟨h₁ D (h1.trans hD), h₂ D (h2.trans hD)⟩⟩

theorem eventuallyOnCharts_forall (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) {ι : Type*} [Fintype ι] {P : ι → ValuationChart (normValuation Ω) K → Prop} (h : ∀ i, EventuallyOnCharts κg (P i)) :
    EventuallyOnCharts κg (fun D => ∀ i, P i D) := by
  choose Cs hG hCs using h
  obtain ⟨C', h0, -, hC'⟩ := exists_dominating_finset hO hE Finset.univ Cs hG C hC
  exact ⟨C', h0, fun D hD i => hCs i D ((hC' i (Finset.mem_univ _)).trans hD)⟩

theorem exists_of_eventuallyOnCharts_adapted {K : IntermediateField k Ω} (hE : HasLocalMonomialization κg (normValuation Ω) K) {P : ValuationChart (normValuation Ω) K → Prop} (hP : EventuallyOnCharts κg P)
    (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) : ∃ D, P D ∧ ∀ ψ ∈ Ψ, D.IsAdaptedMonomial ψ := by
  obtain ⟨C₀, h0, h⟩ := hP
  obtain ⟨D, hD, hS⟩ := exists_dominating_adapted hE C₀ h0 Ψ hΨ
  exact ⟨D, h D hD, hS⟩

theorem mem_and_norm_le_one_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κg (normValuation Ω) K B) {z : Ω}
    (hz : z ∈ B) : z ∈ K ∧ ‖z‖ ≤ 1 :=
  ⟨(hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, (div_one z).symm⟩, hB.2.1 z hz⟩

theorem eventuallyOnCharts_mem_localHenselization [Desingularization.LogResolution.IsPerfectPrimeField k] (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) {K : IntermediateField k Ω} (hV : IsValuedFunctionFieldOverGround κg K)
    (hE : HasLocalMonomialization κg (normValuation Ω) K) (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) {N : ℕ} {b : Fin N → Ω} (hb : IsGaussTuple (normValuation Ω) K.val b 1)
    {z : Ω} (hz : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K b)) (hz1 : ‖z‖ ≤ 1) :
    EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K => z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D b)) := by
  obtain ⟨C₀, h0, h⟩ := hHenselizationInProductCharts κg K hV hE N b hb z hz hz1 C hC
  exact ⟨C₀, isCenterOfFiniteType_of_isDominatedBy hC h0, h⟩

theorem eventuallyOnCharts_apply_mem_localHenselization [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω))
    {K : IntermediateField k Ω} (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) {N : ℕ}
    {a : Fin N → Ω} (ha : IsGaussTuple (normValuation Ω) K.val a 1) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearId κg g)
    (hgK : ∀ f ∈ K, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a)) (C' : ValuationChart (normValuation Ω) K) (hC' : C'.IsCenterOfFiniteType κg) :
    EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K => ∀ f ∈ C'.R, g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) := by
  obtain ⟨p, _, _, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨B, hB, hR⟩ := id hC'
  obtain ⟨s, hs⟩ := hB.1.2.2
  obtain ⟨e, ⟨t⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κg (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isBoundedAlgebraOverGround_centerRing (p := p) hC').ff
  have hsB : ∀ z ∈ s, z ∈ B := fun z hz => hs ▸ Algebra.subset_adjoin (Or.inr hz)
  have one : ∀ z ∈ B, EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K => g z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) := fun z hz =>
    eventuallyOnCharts_mem_localHenselization hHenselizationInProductCharts hV hE C' hC' ha (hgK z (mem_and_norm_le_one_of_isAffineModel hB hz).1) (by rw [hg]; exact (mem_and_norm_le_one_of_isAffineModel hB hz).2)
  refine eventuallyOnCharts_mono (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C' hC') (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C' hC' fun z : s => one z (hsB z z.2))
    (eventuallyOnCharts_forall hO hE C' hC' fun b => one (t.s b) (hB.1.1 _ (t.s b).2)))) fun D ⟨hD, h1, h2⟩ f hf => ?_
  have H := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p (isCenterOfFiniteType_of_isDominatedBy hC' hD) ha
  have hm : ∀ z, z ∈ H.henselizationSubalgebra ↔ z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a) := fun z =>
    H.mem_henselizationSubalgebra_iff.trans (by rw [← Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization_centerSubalgebra]; rfl)
  obtain ⟨ρ, hρ, hl⟩ := hl
  have hκ : ∀ c : κg, g c ∈ H.henselizationSubalgebra := H.apply_mem_of_pBasis_mem t (((g : Ω ≃+* Ω) : Ω →+* Ω).comp κg.subtype)
    ⟨ρ, hρ, fun c => hl c c.2⟩ fun b => (hm _).2 (h2 b)
  have hsub : B ≤ H.henselizationSubalgebra.comap (g : Ω →ₐ[k] Ω) := by
    rw [hs]
    refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · exact hκ ⟨z, hz⟩
    · exact (hm _).2 (h1 ⟨z, hz⟩)
  have hf' : f ∈ (C'.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨x, hx, q, hq, hq1, rfl⟩ := hf'
  rw [map_div₀, ← hm]
  exact H.div_mem (hsub hx) (hsub hq) (by rw [hg]; exact Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.normValuation_eq_one_iff.1 hq1)

end DominatingCharts
end Desingularization.LogResolution.PushedBall
