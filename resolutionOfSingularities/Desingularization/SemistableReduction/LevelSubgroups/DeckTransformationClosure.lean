import Desingularization.SemistableReduction.LevelSubgroups.EmbeddingCoefficients
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma map_mem_topologicalClosure_subfieldClosure (e : E ≃+* E) (hiso : ∀ x, ‖e x‖ = ‖x‖) (R : Subring E) (heR : ∀ x ∈ R, e x ∈ R)
    (x : E) (hx : x ∈ (Subfield.closure (R : Set E)).topologicalClosure) :
    e x ∈ (Subfield.closure (R : Set E)).topologicalClosure := by
  have h1 : Subfield.closure (R : Set E) ≤ (Subfield.closure (R : Set E)).comap (e : E →+* E) :=
    Subfield.closure_le.2 fun y hy => Subfield.subset_closure (heR y hy)
  have hc : Continuous e := (AddMonoidHomClass.isometry_of_norm e hiso).continuous
  exact map_mem_closure hc hx fun y hy => h1 hy
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

theorem norm_sum_map_mul_eq_of_isDeckTransformation (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hδ : IsDeckTransformation Y.S₀ hj δ₀) (d : Y.Kj ≃+* Y.Kj)
    (hdι : ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g)),
      d (ofBoundedSeriesRingHom Y ⟨g, hg⟩) = ofBoundedSeriesRingHom Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g, hg'⟩)
    {c₀ : ℝ} (hc1 : c₀ < 1) (hdc : ∀ x, ‖d x - x‖ ≤ c₀ * ‖x‖)
    (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖ := by
  classical
  haveI : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  have hiso : ∀ x, ‖d x‖ = ‖x‖ := fun x => norm_eq_of_norm_sub_le hc1 (hdc x)
  have hiso' : ∀ x, ‖d.symm x‖ = ‖x‖ := fun x => by
    rw [← hiso (d.symm x), RingEquiv.apply_symm_apply]
  obtain ⟨σ', hσ', hδσ, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  obtain ⟨ρ1, h10, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
  obtain ⟨ρ2, h20, h21, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ'
  have hA1' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left ρ1 ρ2)
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  have hbc : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA1 h10 h11.le hg
  have hbc' : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2 h20 h21.le hg
  set R := (ofBoundedSeriesRingHom Y).range with hR
  have heR : ∀ x ∈ R, d x ∈ R := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨_, hbc g.1 g.2⟩, (hdι g.1 g.2 (hbc g.1 g.2)).symm⟩
  have hsymm : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀, d.symm (ofBoundedSeriesRingHom Y g) = ofBoundedSeriesRingHom Y ⟨_, hbc' g.1 g.2⟩ := by
    intro g
    rw [RingEquiv.symm_apply_eq, hdι _ (hbc' g.1 g.2) (hbc _ (hbc' g.1 g.2))]
    congr 1
    apply Subtype.ext
    show g.1 = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g.1)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1' hA2' hρ0 hρ1 g.2]
    simp only [hδσ]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self g.1).symm
  have heR' : ∀ x ∈ R, d.symm x ∈ R := by
    rintro _ ⟨g, rfl⟩
    rw [hsymm]; exact ⟨_, rfl⟩
  set A := embeddingCoeff Y h with hAdef
  set B := ∑ s, Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castModel Y (h s))) with hBdef
  have hB : ∀ s I, ‖A s I‖ ≤ B := fun s I =>
    (norm_embeddingCoeff_le Y h s I).trans (Finset.single_le_sum (f := fun s => Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castModel Y (h s))))
      (fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hinvR : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => d (x s)) = combinationSupNorm A x := by
    intro x hx
    choose g hg using hx
    have e1 : x = fun s => ofBoundedSeriesRingHom Y ⟨(g s).1, (g s).2⟩ := funext fun s => (hg s).symm
    have e2 : (fun s => d (x s)) = fun s => ofBoundedSeriesRingHom Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (g s).1, hbc _ (g s).2⟩ :=
      funext fun s => by rw [e1]; exact hdι _ _ _
    rw [e2, e1, ← norm_sum_mul_eq_combinationSupNorm, ← norm_sum_mul_eq_combinationSupNorm, norm_sum_ofBoundedSeriesRingHom_mul_eq_tensorSupNorm Y (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (g s).1) (fun s => hbc _ (g s).2) h,
      norm_sum_ofBoundedSeriesRingHom_mul_eq_tensorSupNorm Y (fun s => (g s).1) (fun s => (g s).2) h]
    exact hδ.2.2 r (fun s => (g s).1) _ fun s => (g s).2
  have hinvR' : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => d.symm (x s)) = combinationSupNorm A x := by
    intro x hx
    have := hinvR (fun s => d.symm (x s)) fun s => heR' _ (hx s)
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.symm
  set F := (Subfield.closure (R : Set Y.Kj)).topologicalClosure with hF
  have hFc : IsComplete (F : Set Y.Kj) := (Subfield.isClosed_topologicalClosure _).isComplete
  have hAF : ∀ s I, A s I ∈ F := fun s I =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (embeddingCoeff_mem_range Y h s I))
  have h1 := combinationSupNorm_map_le hB F hFc d hiso (map_mem_topologicalClosure_subfieldClosure d hiso R heR) hAF
    (fun x hx => combinationSupNorm_map_of_mem_closure hB hB0 d hiso R hinvR x hx) c
  have h2 := combinationSupNorm_map_le hB F hFc d.symm hiso' (map_mem_topologicalClosure_subfieldClosure d.symm hiso' R heR') hAF
    (fun x hx => combinationSupNorm_map_of_mem_closure hB hB0 d.symm hiso' R hinvR' x hx) (fun s => d (c s))
  simp only [RingEquiv.symm_apply_apply] at h2
  rw [norm_sum_mul_eq_combinationSupNorm, norm_sum_mul_eq_combinationSupNorm]
  exact le_antisymm h1 h2

end
end Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
