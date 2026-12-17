import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GeneratorRepresentation
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma map_closure (e : E ≃+* E) (hiso : ∀ x, ‖e x‖ = ‖x‖) (R : Subring E) (heR : ∀ x ∈ R, e x ∈ R)
    (x : E) (hx : x ∈ (Subfield.closure (R : Set E)).topologicalClosure) :
    e x ∈ (Subfield.closure (R : Set E)).topologicalClosure := by
  have hle : Subfield.closure (R : Set E) ≤ (Subfield.closure (R : Set E)).comap (e : E →+* E) :=
    Subfield.closure_le.2 fun y hy => Subfield.subset_closure (heR y hy)
  have hcont : Continuous e := (AddMonoidHomClass.isometry_of_norm e hiso).continuous
  exact map_mem_closure hcont hx fun y hy => hle hy
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

theorem isIso_restriction (δ₀ : Fin j → series j Y.P₀) (hδ : IsDeckTransformation Y.S₀ hj δ₀) (d : Y.Kj ≃+* Y.Kj)
    (hdι : ∀ (g : series j Y.P₀) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) (hg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison δ₀ g)),
      d (inclusion Y ⟨g, hg⟩) = inclusion Y ⟨comparison δ₀ g, hg'⟩)
    {c₀ : ℝ} (hc1 : c₀ < 1) (hdc : ∀ x, ‖d x - x‖ ≤ c₀ * ‖x‖)
    (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖ := by
  classical
  haveI : CompleteSpace Y.P₀ := SeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := SeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  have hiso : ∀ x, ‖d x‖ = ‖x‖ := fun x => norm_eq_of_dist_lt hc1 (hdc x)
  have hiso' : ∀ x, ‖d.symm x‖ = ‖x‖ := fun x => by
    rw [← hiso (d.symm x), RingEquiv.apply_symm_apply]
  obtain ⟨σ', hσ', hδσ, -⟩ := SeriesComposition.isAutomorphism_inv hδ.1
  obtain ⟨ρ1, h10, h11, hA1⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hδ.1
  obtain ⟨ρ2, h20, h21, hA2⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hσ'
  have hA1' := SeriesComposition.isAdmissible_mono hA1 (le_max_left ρ1 ρ2)
  have hA2' := SeriesComposition.isAdmissible_mono hA2 (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  have hbc : ∀ g : series j Y.P₀, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison δ₀ g) := fun g hg =>
    SeriesComposition.hasBoundedCoeffs_comp hA1 h10 h11.le hg
  have hbc' : ∀ g : series j Y.P₀, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison σ' g) := fun g hg =>
    SeriesComposition.hasBoundedCoeffs_comp hA2 h20 h21.le hg
  set R := (inclusion Y).range with hR
  have heR : ∀ x ∈ R, d x ∈ R := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨_, hbc g.1 g.2⟩, (hdι g.1 g.2 (hbc g.1 g.2)).symm⟩
  have hsymm : ∀ g : SeriesComposition.bounded (Fin j) Y.P₀, d.symm (inclusion Y g) = inclusion Y ⟨_, hbc' g.1 g.2⟩ := by
    intro g
    rw [RingEquiv.symm_apply_eq, hdι _ (hbc' g.1 g.2) (hbc _ (hbc' g.1 g.2))]
    congr 1
    apply Subtype.ext
    show g.1 = comparison δ₀ (comparison σ' g.1)
    rw [SeriesComposition.comp_comp hA1' hA2' hρ0 hρ1 g.2]
    simp only [hδσ]
    exact (SeriesComposition.comp_X_eq_self g.1).symm
  have heR' : ∀ x ∈ R, d.symm x ∈ R := by
    rintro _ ⟨g, rfl⟩
    rw [hsymm]
    exact ⟨_, rfl⟩
  set A := coefficient Y h with hAdef
  set B := ∑ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Y.S₀.Φ (toValueMonoid Y (h s))) with hBdef
  have hB : ∀ s I, ‖A s I‖ ≤ B := fun s I =>
    (norm_coeff_le Y h s I).trans (Finset.single_le_sum (f := fun s => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Y.S₀.Φ (toValueMonoid Y (h s))))
      (fun s _ => SeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun s _ => SeriesComposition.supNorm_nonneg _
  have hinvR : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → IsNonzero A (fun s => d (x s)) = IsNonzero A x := by
    intro x hx
    choose g hg using hx
    have e1 : x = fun s => inclusion Y ⟨(g s).1, (g s).2⟩ := funext fun s => (hg s).symm
    have e2 : (fun s => d (x s)) = fun s => inclusion Y ⟨comparison δ₀ (g s).1, hbc _ (g s).2⟩ :=
      funext fun s => by rw [e1]; exact hdι _ _ _
    rw [e2, e1, ← exists_representation_generator, ← exists_representation_generator,
      norm_inclusion_sum Y (fun s => comparison δ₀ (g s).1) (fun s => hbc _ (g s).2) h,
      norm_inclusion_sum Y (fun s => (g s).1) (fun s => (g s).2) h]
    exact hδ.2.2 r (fun s => (g s).1) _ fun s => (g s).2
  have hinvR' : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → IsNonzero A (fun s => d.symm (x s)) = IsNonzero A x := by
    intro x hx
    have key := hinvR (fun s => d.symm (x s)) fun s => heR' _ (hx s)
    simp only [RingEquiv.apply_symm_apply] at key
    exact key.symm
  set F := (Subfield.closure (R : Set Y.Kj)).topologicalClosure with hF
  have hFc : IsComplete (F : Set Y.Kj) := (Subfield.isClosed_topologicalClosure _).isComplete
  have hAF : ∀ s I, A s I ∈ F := fun s I =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (coeff_mem Y h s I))
  have h1 := nonzeroOrder_map_le hB F hFc d hiso (map_closure d hiso R heR) hAF
    (fun x hx => nonzeroOrder_closure hB hB0 d hiso R hinvR x hx) c
  have h2 := nonzeroOrder_map_le hB F hFc d.symm hiso' (map_closure d.symm hiso' R heR') hAF
    (fun x hx => nonzeroOrder_closure hB hB0 d.symm hiso' R hinvR' x hx) (fun s => d (c s))
  simp only [RingEquiv.symm_apply_apply] at h2
  rw [exists_representation_generator, exists_representation_generator]
  exact le_antisymm h1 h2

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
