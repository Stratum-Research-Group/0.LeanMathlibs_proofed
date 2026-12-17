import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.FreeLatticeCoordinates
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
universe u

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_neg_indicatorNonFree_mem_torificChartMonoid {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c M m : ℕ} {t : Fin m → Fin r → kˣ}
    {wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ} {g : Fin M → k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} (hgP : ∀ l, g l ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) {m₁ : k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c}
    (hm₁ : m₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hm₁b : m₁.2.2.1 = 0) (hw₁ : wt m₁.2 = 1) :
    ∃ w : k, w ≠ 0 ∧ vk w ≤ 1 ∧ (w, -Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g := by
  have hm0 : m₁.1 ≠ 0 := hm₁.1
  have hg0 : ∀ l, (g l).1 ≠ 0 := fun l => (hgP l).1
  obtain ⟨c0, hc0, hc1, hc⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_forall_mem_polytopeMonoid (vk := vk) t
    (Finset.univ.image fun l : Fin M => ((m₁.1 ^ (l : ℕ))⁻¹, -((l : ℕ) • m₁.2.1)))
  have hA2 : ∀ l : Fin M, (c0 * (m₁.1 ^ (l : ℕ))⁻¹, -((l : ℕ) • m₁.2)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c := by
    intro l
    refine ⟨mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hm0)),
      hc _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩), fun j => ?_⟩
    show 0 ≤ (-((l : ℕ) • m₁.2.2.1)) j
    rw [hm₁b]; simp
  have hA3 : ∀ l : Fin M, (m₁.1 ^ (l : ℕ) / (g l).1, (l : ℕ) • m₁.2 - (g l).2) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.generatorSet vk t wt g := by
    intro l
    refine Or.inr ⟨l, (m₁.1 ^ (l : ℕ), (l : ℕ) • m₁.2),
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pow_mem_of_pairMul_closed (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (fun x hx y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul_mem_extendedExponentMonoid hx hy) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.one_mem_extendedExponentMonoid hm₁ _, ?_, rfl⟩
    show wt ((l : ℕ) • m₁.2) = _
    rw [map_nsmul, hw₁]; simp
  have hB : ∀ l : Fin M, (c0 / (g l).1, -(g l).2) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g := by
    intro l
    have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul_mem_torificChartMonoid (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_of_mem_extendedExponentMonoid (wt := wt) (g := g) (hA2 l)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_of_mem_generatorSet (hA3 l))
    have e : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul (c0 * (m₁.1 ^ (l : ℕ))⁻¹, -((l : ℕ) • m₁.2))
        (m₁.1 ^ (l : ℕ) / (g l).1, (l : ℕ) • m₁.2 - (g l).2) =
        (c0 / (g l).1, -(g l).2) := by
      refine Prod.ext ?_ ?_
      · show c0 * (m₁.1 ^ (l : ℕ))⁻¹ * (m₁.1 ^ (l : ℕ) / (g l).1) = c0 / (g l).1
        rw [mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ hm0), mul_one_div]
      · show -((l : ℕ) • m₁.2) + ((l : ℕ) • m₁.2 - (g l).2) = -(g l).2
        abel
    rwa [e] at h
  have hG : (∏ l, (g l).1 ^ 1, ∑ l, 1 • (g l).2) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c :=
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.prod_pow_mem_of_pairMul_closed (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (fun x hx y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul_mem_extendedExponentMonoid hx hy) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.one_mem_extendedExponentMonoid Finset.univ g
      (fun l _ => hgP l) fun _ => 1
  simp only [pow_one, one_smul] at hG
  have hA1 : (∏ l, (g l).1, ∑ l, (g l).2 - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c := by
    refine ⟨hG.1, ?_, fun j => ?_⟩
    · have h2 := hG.2.1
      have e : (∑ l, (g l).2 - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g).1 = (∑ l, (g l).2).1 := by
        show (∑ l, (g l).2).1 - (0 : Fin r → ℤ) = _
        rw [sub_zero]
      show (∏ l, (g l).1, (∑ l, (g l).2 - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g).1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t
      rw [e]; exact h2
    · show 0 ≤ (∑ l, (g l).2).2.1 j - (if j ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) then (0 : ℤ) else 1)
      have hs : (∑ l, (g l).2).2.1 j = ∑ l, (g l).2.2.1 j := by
        rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
      rw [hs]
      split_ifs with hj
      · rw [sub_zero]; exact Finset.sum_nonneg fun l _ => (hgP l).2.2 j
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.mem_freeDirections] at hj
        push_neg at hj
        obtain ⟨l, hl⟩ := hj
        have h0 : 0 ≤ (g l).2.2.1 j := (hgP l).2.2 j
        have h1 : (1 : ℤ) ≤ (g l).2.2.1 j := by
          have : (g l).2.2.1 j ≠ 0 := hl
          omega
        have h2 : (g l).2.2.1 j ≤ ∑ l, (g l).2.2.1 j :=
          Finset.single_le_sum (f := fun l => (g l).2.2.1 j) (fun l _ => (hgP l).2.2 j)
            (Finset.mem_univ l)
        omega
  have hC : (∏ l, (c0 / (g l).1) ^ 1, ∑ l, 1 • (-(g l).2)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g :=
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.prod_pow_mem_of_pairMul_closed (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g) (fun x hx y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul_mem_torificChartMonoid hx hy) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.one_mem_torificChartMonoid Finset.univ
      (fun l => (c0 / (g l).1, -(g l).2)) (fun l _ => hB l) fun _ => 1
  simp only [pow_one, one_smul] at hC
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul_mem_torificChartMonoid (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_of_mem_extendedExponentMonoid (wt := wt) (g := g) hA1) hC
  have e : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.pairMul (∏ l, (g l).1, ∑ l, (g l).2 - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g) (∏ l, c0 / (g l).1, ∑ l, -(g l).2) =
      (c0 ^ M, -Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g) := by
    refine Prod.ext ?_ ?_
    · show (∏ l, (g l).1) * ∏ l, c0 / (g l).1 = c0 ^ M
      rw [← Finset.prod_mul_distrib]
      have : ∀ l ∈ (Finset.univ : Finset (Fin M)), (g l).1 * (c0 / (g l).1) = c0 :=
        fun l _ => mul_div_cancel₀ _ (hg0 l)
      rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · show ∑ l, (g l).2 - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g + ∑ l, -(g l).2 = -Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.indicatorNonFree g
      rw [Finset.sum_neg_distrib]; abel
  rw [e] at h
  exact ⟨c0 ^ M, pow_ne_zero _ hc0, by rw [map_pow]; exact pow_le_one' hc1 M, h⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
