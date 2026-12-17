import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonFreeIndicator
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificChartMonoidPowers
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
universe u

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_polytopeMonoid_eq_torificChartMonoid_freeLattice {k : Type u} [Field k] [IsAlgClosed k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (hM2 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationOfGeneratorsIsPolytopeMonoid.{u})
    {r c M m : ℕ} {t : Fin m → Fin r → kˣ} {wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ} {g : Fin M → k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} {q : ℤ} (hm : 0 < m) (hM : 0 < M)
    (hgP : ∀ l, g l ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hgw : ∀ l, wt (g l).2 = (l : ℕ)) (hq : q * wt (0, 0, 1) = M)
    {m₁ : k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} (hm₁ : m₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hm₁b : m₁.2.2.1 = 0) (hw₁ : wt m₁.2 = 1)
    (hnc : ∀ a : k, (a, (0 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g → vk a ≤ 1) :
    ∃ (r' m' : ℕ) (ι : (Fin r' → ℤ) ≃+ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) (t' : Fin m' → Fin r' → kˣ), 0 < m' ∧
      ∀ (a : k) (z : Fin r' → ℤ), a ≠ 0 → ((a, ((ι z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g ↔ (a, z) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t') := by
  obtain ⟨S₀, hS, hgen⟩ := hM1 k vk r m t hm
  have hw0' : wt (0, 0, 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact absurd hq.symm (by exact_mod_cast hM.ne')
  obtain ⟨r', ⟨ι'⟩⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.exists_addEquiv_fin_arrow_int (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g))
  let ι : (Fin r' → ℤ) ≃+ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) := ι'.symm
  obtain ⟨w, hw0, hwv, hE⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_neg_indicatorNonFree_mem_torificChartMonoid (wt := wt) hgP hm₁ hm₁b hw₁
  let ρ : Fin m × Option (Fin c) → ((Fin r' → ℤ) →+ Additive kˣ) := fun so =>
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.baseVertexCharacter (t so.1) (Units.mk0 w hw0) so.2).comp ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)).subtype.comp ι.toAddMonoidHom)
  obtain ⟨mT, tT, hmT, htT0⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_polytopeMonoid_of_characters (vk := vk) ρ
  have htT : ∀ a z, (a, z) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk tT ↔ ∀ s o, vk (a * ((Additive.toMul (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.baseVertexCharacter (t s) (Units.mk0 w hw0) o
      ((ι z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) : kˣ) : k)) ≤ 1 :=
    fun a z => (htT0 (a, z)).trans ⟨fun h s o => h (s, o), fun h so => h so.1 so.2⟩
  have hmT0 : 0 < mT := by
    rw [hmT, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]
    exact Nat.mul_pos hm (Nat.succ_pos _)
  have hS2 : ∀ s ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.shiftedRepresentativeGenerators S₀ q hM ι wt, s.1 ≠ 0 := by
    intro s hs
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hl
    exact div_ne_zero (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_extendedExponentMonoid_of_mem_weightRepresentatives S₀ wt hS _ (Finset.mem_filter.1 hσ).1).1.1 (hgP l).1
  have hnc' : ∀ a : k, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk tT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.shiftedRepresentativeGenerators S₀ q hM ι wt) (a, 0) → vk a ≤ 1 := by
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_of_generatedByPolytopeMonoidAnd_pow S₀ hS q hM ι hw0 hE htT (n := 1) one_pos ha0 (by simpa using ha)
      exact hnc a (by simpa using h)
  obtain ⟨m'', t'', hm'', hcut⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.saturationAdjoinIsPolytopeMonoid_of_isAlgClosed vk hM1 hM2 r' mT tT (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.shiftedRepresentativeGenerators S₀ q hM ι wt) hmT0 hS2 hnc'
  refine ⟨r', m'', ι, t'', hm'', fun a z ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, hn, hG⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_pow_generatedByPolytopeMonoidAnd S₀ q hM ι hw0 hS hgen hw0' hgP hgw hq hwv htT h (fun i hi => (ι z).2 i hi)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.freeLatticeCoords_coe_equiv] at hG
    exact (hcut (a, z)).2 ⟨n, hn, hG⟩
  · obtain ⟨n, hn, hG⟩ := (hcut (a, z)).1 h
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_of_generatedByPolytopeMonoidAnd_pow S₀ hS q hM ι hw0 hE htT hn ha hG

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
