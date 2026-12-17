import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusInvariantSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialAffineCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
universe u

theorem toFun_pow_of_support_eq_top {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {η : SeminormPoint vk K}
    (hR : η.R = ⊤) (f : K) (n : ℕ) : η.v (f ^ n) = η.v f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, η.one]
  | succ n ih => rw [pow_succ, η.mul _ (mem_support_of_support_eq_top hR _) _ (mem_support_of_support_eq_top hR _), ih, pow_succ]

theorem exists_pow_succ_div_prod_boundaryCoord_mem {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {η : SeminormPoint vk K}
    (C : FramedSemistableRing η) {f : K} (hf : f ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) :
    ∃ N : ℕ, f ^ (N + 1) / ∏ i, C.x i ∈ C.R := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup.exists_eq_mul_algebraMap_of_mem_span_valuation_lt_one hf
  have hpos : 0 < vk C.ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 C.ϖne)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos hc
  refine ⟨n, ?_⟩
  have h1 : algebraMap k K (c ^ (n + 1)) = algebraMap k K (c ^ (n + 1) / C.ϖ) * algebraMap k K C.ϖ := by
    rw [← map_mul, div_mul_cancel₀ _ C.ϖne]
  have e : (r * algebraMap k K c) ^ (n + 1) / ∏ i, C.x i =
      r ^ (n + 1) * algebraMap k K (c ^ (n + 1) / C.ϖ) * (algebraMap k K C.ϖ / ∏ i, C.x i) := by
    rw [mul_pow, ← map_pow, h1]; ring
  rw [e]
  refine C.R.mul_mem (C.R.mul_mem (C.R.pow_mem hr _) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup.algebraMap_mem_of_valuation_le_one C.R ?_)) C.x0
  rw [map_div₀, map_pow]
  exact div_le_one_of_le₀ ((pow_le_pow_of_le_one zero_le hc.le (Nat.le_succ n)).trans hn.le) zero_le

theorem exists_framedSemistableRing_of_localUniformization {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {n : ℕ} (hK : LocalUniformizationAtTorusInvariant vk n) {K : Type u} [Field K] [Algebra k K]
    {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {η : SeminormPoint vk K} {A R₀ A' R₀' : Subalgebra vk.integer K}
    {P : List (LocalPresentation vk K)} (hS : TorusInvariantSetup K₀ χ η A R₀ P) (hS' : TorusInvariantSetup K₀ χ η A' R₀' P)
    (hn : Algebra.trdeg k K₀ ≤ n) (Ψ : Finset K) (hΨ : 0 ∉ Ψ) {h0 : K} (hh0 : h0 ≠ 0)
    (hv : ∀ f ∈ A', η.v f ≤ 1) :
    ∃ C : FramedSemistableRing η, C.IsChart ∧ C.HasMonomialDenominators A' ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ C.IsMonomial h0 ∧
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
    have h1 := η.mul f (mem_support_of_support_eq_top hS'.val f) c (mem_support_of_support_eq_top hS'.val c)
    rw [← hfc] at h1
    rw [h1]
    have := hv c hcA
    have := η.nonneg f
    nlinarith
  obtain ⟨b0, hb0A, hb00, hb0d⟩ := exists_common_denominator_of_isFractionSubalgebra hS'.fg hS.frac
  have H : ∀ p : LocalPresentation vk K, ∃ S : Subalgebra vk.integer K, ∃ b : K, p ∈ P →
      IsFamilyAt η R₀' S p ∧ b ∈ S ∧ b ≠ 0 ∧ ∀ f ∈ A', ∃ t : ℕ, f * b ^ t ∈ S := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨S, hSf⟩ := hS'.fam p hp
      obtain ⟨b, hb, hb0, hd⟩ := exists_common_denominator_of_isFractionSubalgebra hS'.fg hSf.frac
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
  obtain ⟨N, hN⟩ := exists_pow_succ_div_prod_boundaryCoord_mem C (sf0.2.2 hf0v)
  have hf0N : η.v (f0 ^ (N + 1)) < 1 := by
    rw [toFun_pow_of_support_eq_top hS'.val]; exact pow_lt_one₀ (η.nonneg f0) hf0v (Nat.succ_ne_zero N)
  refine ⟨C, hch, hden, fun ψ hψ => hsees ψ (hmem ψ (Or.inl hψ)),
    (hsees h0 (hmem h0 (Or.inr (Or.inl rfl)))).1,
    ⟨f0 ^ (N + 1), pow_mem hf0A _, pow_ne_zero _ hf00, hf0N, isMonomial_pow C sf0.1 _, hN⟩, ?_, ?_, ?_⟩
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

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift
