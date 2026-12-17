import Desingularization.SemistableReduction.SncBlowups.MonomialDenominatorCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLiftOfRadiusPow
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
universe u

theorem exists_regularChart_of_setup {k : Type u} [Field k] {n : ℕ} (hK : ChartsSeeingFunctionsExist k n) {K : Type u} [Field K] [Algebra k K]
    {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {η : Desingularization.LogRegularModels.SeminormPoint k K} {A R₀ A' R₀' : Subalgebra k K}
    {P : List (LocalPresentation k K)} (hS : TorusInvariantData K₀ χ η A R₀ P) (hS' : TorusInvariantData K₀ χ η A' R₀' P)
    (hn : Algebra.trdeg k K₀ ≤ n) (Ψ : Finset K) (hΨ : 0 ∉ Ψ) {h0 : K} (hh0 : h0 ≠ 0)
    (hv : ∀ f ∈ A', η.v f ≤ 1) :
    ∃ C : LogCoordinateSystem η, C.IsChart ∧ C.HasMonomialDenominators A' ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ C.IsMonomial h0 ∧
      (∃ f0 ∈ A', f0 ≠ 0 ∧ η.v f0 < 1 ∧ C.IsMonomial f0 ∧ f0 / ∏ i, C.x i ∈ C.R) ∧
      (∀ f ∈ A', ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A) ∧
      (∀ p ∈ P, ∃ S, IsFamilyAt η R₀' S p ∧ ∀ f ∈ A', ∃ b ∈ S, C.IsMonomial b ∧ f * b ∈ S) ∧
      (∀ p ∈ P, p.T ∈ C.R) := by
  classical
  obtain ⟨f, hf0, hfv⟩ := hS'.nt
  obtain ⟨f0, hf0A, c, hcA, hc0, hfe⟩ := hS'.frac f
  have hf00 : f0 ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hfe, zero_div])
  have hf0v : η.v f0 < 1 := by
    have hfc : f0 = f * c := by rw [hfe, div_mul_cancel₀ _ hc0]
    have h1 := η.mul f (mem_ring_of_eq_top hS'.val f) c (mem_ring_of_eq_top hS'.val c)
    rw [← hfc] at h1
    rw [h1]
    have := hv c hcA
    have := η.nonneg f
    nlinarith
  obtain ⟨b0, hb0A, hb00, hb0d⟩ := exists_ne_zero_common_denominator hS'.fg hS.frac
  have H : ∀ p : LocalPresentation k K, ∃ S : Subalgebra k K, ∃ b : K, p ∈ P →
      IsFamilyAt η R₀' S p ∧ b ∈ S ∧ b ≠ 0 ∧ ∀ f ∈ A', ∃ t : ℕ, f * b ^ t ∈ S := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨S, hSf⟩ := hS'.fam p hp
      obtain ⟨b, hb, hb0, hd⟩ := exists_ne_zero_common_denominator hS'.fg hSf.frac
      exact ⟨S, b, fun _ => ⟨hSf, hb, hb0, hd⟩⟩
    · exact ⟨⊥, 0, fun h => absurd h hp⟩
  choose Sf bf hbf using H
  set Ψ' : Finset K := Ψ ∪ {h0, f0, b0} ∪ (P.map bf).toFinset ∪ ((P.map LocalPresentation.T).toFinset.filter (· ≠ 0))
    with hΨ'
  have hΨ'0 : (0 : K) ∉ Ψ' := by
    simp only [hΨ', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
      Finset.mem_filter]
    rintro (((h | h | h | h) | ⟨p, hp, hb⟩) | ⟨_, hne⟩)
    · exact hΨ h
    · exact hh0 h.symm
    · exact hf00 h.symm
    · exact hb00 h.symm
    · exact (hbf p hp).2.2.1 hb
    · exact hne rfl
  obtain ⟨C, hch, hden, hsees⟩ := hK K₀ χ η A' R₀' P hS' hn Ψ' hΨ'0
  have hmem : ∀ x, x ∈ Ψ ∨ x = h0 ∨ x = f0 ∨ x = b0 → x ∈ Ψ' := by
    intro x hx
    simp only [hΨ', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmb : ∀ p ∈ P, bf p ∈ Ψ' := fun p hp => by
    simp only [hΨ', Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
  have hmT : ∀ p ∈ P, p.T ≠ 0 → p.T ∈ Ψ' := fun p hp hT => by
    simp only [hΨ', Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨⟨p, hp, rfl⟩, hT⟩
  have sf0 := hsees f0 (hmem f0 (Or.inr (Or.inr (Or.inl rfl))))
  have sb0 := hsees b0 (hmem b0 (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨C, hch, hden, fun ψ hψ => hsees ψ (hmem ψ (Or.inl hψ)),
    (hsees h0 (hmem h0 (Or.inr (Or.inl rfl)))).1, ⟨f0, hf0A, hf00, hf0v, sf0.1, sf0.2.2 hf0v⟩, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht⟩ := hb0d f hf
    exact ⟨b0 ^ t, pow_mem hb0A t, isMonomial_pow C sb0.1 t, ht⟩
  · intro p hp
    refine ⟨Sf p, (hbf p hp).1, fun f hf => ?_⟩
    obtain ⟨t, ht⟩ := (hbf p hp).2.2.2 f hf
    exact ⟨bf p ^ t, pow_mem (hbf p hp).2.1 t, isMonomial_pow C (hsees _ (hmb p hp)).1 t, ht⟩
  · intro p hp
    by_cases hT : p.T = 0
    · rw [hT]
      exact zero_mem _
    · exact (hsees _ (hmT p hp hT)).2.1 (hbf p hp).1.T_le

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLiftOfRadiusPow
