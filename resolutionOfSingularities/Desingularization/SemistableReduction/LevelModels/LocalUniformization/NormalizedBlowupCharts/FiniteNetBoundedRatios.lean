import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CellConditions
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

namespace CellCover

lemma two_sub_inv_le {D : ℝ} (hD : 1 < D) : 2 - D⁻¹ ≤ D := by
  have h0 : 0 < D := by linarith
  have h1 : D * D⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  nlinarith [sq_nonneg (D - 1), inv_pos.mpr h0]

end CellCover

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CellCover in
theorem existsFiniteNetBoundedRatios : ExistsCellDecomposition.ExistsFiniteNetBoundedRatios.{u} := by
  intro ι _ Q Z cen E D hQ hpos hD hfin
  classical
  set S : Finset (ι → ℤ) := hfin.toFinset.biUnion E with hS
  let Φ : (ι → ℝ) × (ι → ℝ) → (S → ℝ) := fun p e => ∏ b, (p.2 b / p.1 b) ^ (e.1 b)
  have hcont : ContinuousOn Φ (Q ×ˢ Q) := by
    apply continuousOn_pi.2
    intro e
    apply continuousOn_finsetProd
    intro b _
    apply ContinuousOn.zpow₀
    · apply ContinuousOn.div
      · exact ((continuous_apply b).comp continuous_snd).continuousOn
      · exact ((continuous_apply b).comp continuous_fst).continuousOn
      · intro p hp
        exact (hpos p.1 hp.1 b).ne'
    · intro p hp
      left
      exact div_ne_zero (hpos p.2 hp.2 b).ne' (hpos p.1 hp.1 b).ne'
  have huc := (hQ.prod hQ).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε : (0 : ℝ) < 1 - D⁻¹ := by
    have : D⁻¹ < 1 := inv_lt_one_of_one_lt₀ hD
    linarith
  obtain ⟨δ, hδ, hδc⟩ := huc (1 - D⁻¹) hε
  have hnet : ∀ z : Z, ∃ t : Set (ι → ℝ), t ⊆ Q ∩ cen ⁻¹' {z} ∧ t.Finite ∧
      Q ∩ cen ⁻¹' {z} ⊆ ⋃ y ∈ t, Metric.ball y δ := fun z =>
    Metric.finite_approx_of_totallyBounded (hQ.totallyBounded.subset Set.inter_subset_left) δ hδ
  choose t ht hft hcov using hnet
  refine ⟨hfin.toFinset.biUnion (fun z => (hft z).toFinset), ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset] at hy
    obtain ⟨z, _, hyz⟩ := hy
    exact (ht z hyz).1
  · intro r' hr'
    have hmem : r' ∈ Q ∩ cen ⁻¹' {cen r'} := ⟨hr', rfl⟩
    have := hcov (cen r') hmem
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨y, hy, hdist⟩ := this
    have hyQ := (ht _ hy).1
    have hyc : cen y = cen r' := (ht _ hy).2
    refine ⟨y, ?_, hyc, ?_⟩
    · simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset]
      exact ⟨cen r', ⟨r', hr', rfl⟩, hy⟩
    · intro e he
      have heS : e ∈ S := by
        rw [hS, Finset.mem_biUnion]
        exact ⟨cen y, (Set.Finite.mem_toFinset hfin).2 ⟨y, hyQ, rfl⟩, he⟩
      have hd : dist ((y, r') : (ι → ℝ) × (ι → ℝ)) (r', r') < δ := by
        rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg]
        rw [dist_comm]; exact hdist
      have h1 := hδc (y, r') ⟨hyQ, hr'⟩ (r', r') ⟨hr', hr'⟩ hd
      have h2 := lt_of_le_of_lt (dist_le_pi_dist _ _ ⟨e, heS⟩) h1
      have hone : Φ (r', r') ⟨e, heS⟩ = 1 := by
        simp only [Φ]
        apply Finset.prod_eq_one
        intro b _
        rw [div_self (hpos r' hr' b).ne', one_zpow]
      rw [hone, Real.dist_eq, abs_lt] at h2
      have h3 := two_sub_inv_le hD
      simp only [Φ] at h2
      constructor <;> linarith [h2.1, h2.2]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
