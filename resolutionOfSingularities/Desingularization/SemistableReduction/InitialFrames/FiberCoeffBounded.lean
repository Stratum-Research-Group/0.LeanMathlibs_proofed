import Desingularization.SemistableReduction.InitialFrames.TensorSupNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

noncomputable def fiberCoeffBounded (S : PowerSeriesModel p ι t j) (hj : j ≤ n) {r : ℕ} (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨frameCoeff hj (S.Φ (h₀ s)) I, hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (isBounded_embedding S _) I⟩

noncomputable def fiberCoeffComp (S : PowerSeriesModel p ι t j) (hj : j ≤ n) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {r : ℕ}
    (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (fiberCoeffBounded S hj h₀ I s).1, isBounded_comp hδ (fiberCoeffBounded S hj h₀ I s).2⟩

lemma norm_sum_mul_evalExtendVarsRingHom_mul_norm {r : ℕ} (c : Fin r → E'.Q) (d : E'.Q) (g W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hg : ∀ s, evalExtendVarsRingHom Y E' ha (g s) = d * c s) :
    ‖∑ s, c s * evalExtendVarsRingHom Y E' ha (W s)‖ * ‖d‖ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) := by
  rw [mul_comm, ← norm_mul, Finset.mul_sum]
  have e : ∑ s, d * (c s * evalExtendVarsRingHom Y E' ha (W s)) = evalExtendVarsRingHom Y E' ha (∑ s, g s * W s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hg]; ring
  rw [e, norm_evalExtendVarsRingHom]
  congr 1
  simp

lemma norm_sum_evalExtendVars_fiberCoeff_le_iff (hL : NormEquivalenceTransferOfBounded.{u}) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S₀ hj δ) {r : ℕ} (h₀ : Fin r → S₀.M)
    (c : Fin r → E'.Q) (ρ : ℝ) :
    (∀ I, ‖∑ s, c s * evalExtendVarsRingHom Y E' ha (fiberCoeffBounded S₀ hj h₀ I s)‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * evalExtendVarsRingHom Y E' ha (fiberCoeffComp S₀ hj hδ.1 h₀ I s)‖ ≤ ρ := by
  set R := (evalExtendVarsRingHom Y E' ha).range
  set K₀ := Subfield.closure (R : Set E'.Q)
  have hmem : ∀ g, evalExtendVarsRingHom Y E' ha g ∈ K₀ := fun g => Subfield.subset_closure ⟨g, rfl⟩
  set C : ℝ := ∑ s, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))
  have hVC : ∀ I s, Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeffBounded S₀ hj h₀ I s).1 ≤ C := fun I s =>
    (supNorm_fiberCoeff_le_supNorm hj (isBounded_embedding S₀ _) I).trans
      (Finset.single_le_sum (f := fun s => Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))) (fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  refine hL K₀ E'.Q K₀.subtype (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) r (fun I s => ⟨_, hmem (fiberCoeffBounded S₀ hj h₀ I s)⟩)
    (fun I s => ⟨_, hmem (fiberCoeffComp S₀ hj hδ.1 h₀ I s)⟩) C (fun y => rfl) (fun I s => ⟨?_, ?_⟩) ?_ c ρ
  · show ‖evalExtendVarsRingHom Y E' ha _‖ ≤ C
    rw [norm_evalExtendVarsRingHom]; exact hVC I s
  · show ‖evalExtendVarsRingHom Y E' ha _‖ ≤ C
    rw [norm_evalExtendVarsRingHom]; exact (Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ.1 (fiberCoeffBounded S₀ hj h₀ I s).2).trans (hVC I s)
  intro c0 ρ0
  obtain ⟨d, hdR, hd0, hdc⟩ := exists_mul_mem_of_mem_subfieldClosure R (fun s => (c0 s : E'.Q)) (fun s => (c0 s).2)
  choose g hg using fun s => (hdc s)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hn : ∀ W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (hW : ∀ s, evalExtendVarsRingHom Y E' ha (W s) ∈ K₀) →
      (‖∑ s, c0 s * (⟨_, hW s⟩ : K₀)‖ ≤ ρ0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) ≤ ρ0 * ‖d‖) := by
    intro W hW
    rw [← norm_sum_mul_evalExtendVarsRingHom_mul_norm Y E' ha (fun s => (c0 s : E'.Q)) d g W hg, mul_le_mul_iff_left₀ hdpos]
    have : ((∑ s, c0 s * (⟨_, hW s⟩ : K₀) : K₀) : E'.Q) = ∑ s, (c0 s : E'.Q) * evalExtendVarsRingHom Y E' ha (W s) := by
      simp
    rw [← this]; rfl
  simp_rw [hn]
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s).1 := fun s => (g s).2
  exact supNorm_sum_fiberCoeff_le_iff_of_isDeckTransformation S₀ hj hδ hg' h₀ (ρ0 * ‖d‖)

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
