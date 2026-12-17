import Desingularization.SemistableReduction.LevelSubgroups.DisplacementNormLevelField
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

def castModel (h : Y.S.M) : Y.S₀.M := ⟨(h : K), Y.M_eq ▸ h.2⟩

lemma isBounded_initialState_embedding (h : Y.S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h) := ⟨_, fun I => Y.S₀.vc.contr h I⟩

noncomputable def boundedEmbedding (h : Y.S₀.M) : Y.O := ⟨Y.S₀.Φ h, (Y.O_eq _).2 (isBounded_initialState_embedding Y h)⟩

lemma seriesEvaluation_boundedEmbedding (h : Y.S₀.M) : Y.ξ (boundedEmbedding Y h) = η h := Y.ξ_L h _ rfl

noncomputable def embeddingCoeff {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Y.Kj :=
  ofBoundedSeriesRingHom Y ⟨frameCoeff hj (Y.S₀.Φ (castModel Y (h s))) I, hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (isBounded_initialState_embedding Y _) I⟩

lemma norm_embeddingCoeff_le {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖embeddingCoeff Y h s I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castModel Y (h s))) := by
  rw [embeddingCoeff, norm_ofBoundedSeriesRingHom]; exact supNorm_fiberCoeff_le_supNorm hj (isBounded_initialState_embedding Y _) I

lemma embeddingCoeff_mem_range {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    embeddingCoeff Y h s I ∈ (ofBoundedSeriesRingHom Y).range := ⟨_, rfl⟩

theorem norm_sum_mul_eq_combinationSupNorm {r : ℕ} (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (c s : P) * η (h s)‖ = combinationSupNorm (embeddingCoeff Y h) c := by
  classical
  set f : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Y.Kj := fun s I => embeddingCoeff Y h s I with hf
  have hfb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s) := fun s => ⟨_, fun I => norm_embeddingCoeff_le Y h s I⟩
  have hζf : ∀ s, (Y.ζ ⟨f s, hfb s⟩ : P) = η (h s) := by
    intro s
    rw [Y.ζ_O (boundedEmbedding Y (castModel Y (h s))) ⟨f s, hfb s⟩ (fun I a ha => by
      show ((embeddingCoeff Y h s I : Y.Kj) : P) = _
      rw [embeddingCoeff, coe_ofBoundedSeriesRingHom]; congr 1; exact Subtype.ext ha.symm), seriesEvaluation_boundedEmbedding]
    rfl
  have hbS : ∀ S : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s) := fun S =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb s)
  have hsum : ∀ (S : Finset (Fin r)) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s)),
      (Y.ζ ⟨_, hb⟩ : P) = ∑ s ∈ S, (c s : P) * η (h s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hb
      conv_rhs => rw [Finset.sum_empty]
      have := Y.ζ_C 0 ⟨_, hb⟩ (by simp)
      simpa using this
    | insert a S ha ih =>
      intro hb
      have hCa : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (c a) * f a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb a)
      conv_rhs => rw [Finset.sum_insert ha]
      rw [Y.ζ_add ⟨_, hCa⟩ ⟨_, hbS S⟩ ⟨_, hb⟩ (by simp [Finset.sum_insert ha]), Subfield.coe_add,
        ih (hbS S), Y.ζ_mul ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ ⟨_, hfb a⟩ ⟨_, hCa⟩ rfl, Subfield.coe_mul,
        Y.ζ_C (c a) ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ rfl, hζf]
  have hb := hbS Finset.univ
  have hζ := hsum Finset.univ hb
  rw [← hζ]
  show ‖Y.ζ ⟨_, hb⟩‖ = _
  rw [Y.ζ_iso]
  unfold Desingularization.NonarchimedeanAnalysis.supNorm combinationSupNorm
  congr 1; ext I
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul]; rfl

theorem norm_sum_ofBoundedSeriesRingHom_mul_eq_tensorSupNorm {r : ℕ} (g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → Y.S.M) :
    ‖∑ s, ((ofBoundedSeriesRingHom Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s)‖ = tensorSupNorm Y.S₀ hj g (fun s => castModel Y (h s)) := by
  have e : ∑ s, ((ofBoundedSeriesRingHom Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s) =
      Y.ξ (∑ s, ofBoundedSeries Y ⟨g s, hg s⟩ * boundedEmbedding Y (castModel Y (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, seriesEvaluation_boundedEmbedding, coe_ofBoundedSeriesRingHom]; rfl
  rw [e, Y.ξ_iso]
  unfold tensorSupNorm
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

end
end Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
