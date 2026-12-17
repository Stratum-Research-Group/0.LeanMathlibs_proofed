import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : IsInDomain a)

noncomputable def CenterValuation (S : ChartPredatum p ι t j) (hj : j ≤ n) {r : ℕ} (h₀ : Fin r → S.M) (I : valuationVector n j →₀ ℕ) (s : Fin r) :
    bounded (Fin j) P :=
  ⟨coordinateValuation hj (S.Φ (h₀ s)) I, hasBoundedCoeffs_coeffSeq hj (hasBoundedCoeffs_Phi S _) I⟩

noncomputable def DivisorValuation (S : ChartPredatum p ι t j) (hj : j ≤ n) {δ : Fin j → series j P} (hδ : IsAutomorphism δ) {r : ℕ}
    (h₀ : Fin r → S.M) (I : valuationVector n j →₀ ℕ) (s : Fin r) : bounded (Fin j) P :=
  ⟨comparison δ (CenterValuation S hj h₀ I s).1, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_comp hδ (CenterValuation S hj h₀ I s).2⟩

lemma subst_sum {r : ℕ} (c : Fin r → E'.Q) (d : E'.Q) (g W : Fin r → bounded (Fin j) P)
    (hg : ∀ s, psi Y E' ha (g s) = d * c s) :
    ‖∑ s, c s * psi Y E' ha (W s)‖ * ‖d‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, (g s).1 * (W s).1) := by
  rw [mul_comm, ← norm_mul, Finset.mul_sum]
  have e : ∑ s, d * (c s * psi Y E' ha (W s)) = psi Y E' ha (∑ s, g s * W s) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hg]; ring
  rw [e, norm_subst_eq]
  congr 1
  simp

lemma supNorm_bound_succ (hL : lInftyDist.{u}) {δ : Fin j → series j P} (hδ : IsDeckTransformation S₀ hj δ) {r : ℕ} (h₀ : Fin r → S₀.M)
    (c : Fin r → E'.Q) (ρ : ℝ) :
    (∀ I, ‖∑ s, c s * psi Y E' ha (CenterValuation S₀ hj h₀ I s)‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * psi Y E' ha (DivisorValuation S₀ hj hδ.1 h₀ I s)‖ ≤ ρ := by
  set R := (psi Y E' ha).range
  set K₀ := Subfield.closure (R : Set E'.Q)
  have hmem : ∀ g, psi Y E' ha g ∈ K₀ := fun g => Subfield.subset_closure ⟨g, rfl⟩
  set C : ℝ := ∑ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (S₀.Φ (h₀ s))
  have hVC : ∀ I s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (CenterValuation S₀ hj h₀ I s).1 ≤ C := fun I s =>
    (supNorm_coeffSeq_le hj (hasBoundedCoeffs_Phi S₀ _) I).trans
      (Finset.single_le_sum (f := fun s => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (S₀.Φ (h₀ s))) (fun s _ => supNorm_nonneg _) (Finset.mem_univ s))
  refine hL K₀ E'.Q K₀.subtype (valuationVector n j →₀ ℕ) r (fun I s => ⟨_, hmem (CenterValuation S₀ hj h₀ I s)⟩)
    (fun I s => ⟨_, hmem (DivisorValuation S₀ hj hδ.1 h₀ I s)⟩) C (fun y => rfl) (fun I s => ⟨?_, ?_⟩) ?_ c ρ
  · show ‖psi Y E' ha _‖ ≤ C
    rw [norm_subst_eq]; exact hVC I s
  · show ‖psi Y E' ha _‖ ≤ C
    rw [norm_subst_eq]; exact (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.supNorm_comp_le hδ.1 (CenterValuation S₀ hj h₀ I s).2).trans (hVC I s)
  intro c0 ρ0
  obtain ⟨d, hdR, hd0, hdc⟩ := exists_common_denominator R (fun s => (c0 s : E'.Q)) (fun s => (c0 s).2)
  choose g hg using fun s => (hdc s)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hn : ∀ W : Fin r → bounded (Fin j) P, (hW : ∀ s, psi Y E' ha (W s) ∈ K₀) →
      (‖∑ s, c0 s * (⟨_, hW s⟩ : K₀)‖ ≤ ρ0 ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, (g s).1 * (W s).1) ≤ ρ0 * ‖d‖) := by
    intro W hW
    rw [← subst_sum Y E' ha (fun s => (c0 s : E'.Q)) d g W hg, mul_le_mul_iff_left₀ hdpos]
    have : ((∑ s, c0 s * (⟨_, hW s⟩ : K₀) : K₀) : E'.Q) = ∑ s, (c0 s : E'.Q) * psi Y E' ha (W s) := by
      simp
    rw [← this]; rfl
  simp_rw [hn]
  have hg' : ∀ s, IsBounded (g s).1 := fun s => (g s).2
  exact coeff_deck_transformation S₀ hj hδ hg' h₀ (ρ0 * ‖d‖)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
