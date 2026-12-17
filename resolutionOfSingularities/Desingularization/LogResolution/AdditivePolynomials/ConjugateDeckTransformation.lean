import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismComp
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero.Conjugation
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def conjugate (σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i)) (τu m)

lemma hasBoundedCoeffs_of_isPolydiscAutomorphism {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A m) := ⟨1, (hA.1 m).1⟩

variable {σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma isPolydiscAutomorphism_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (conjugate σ τu δ) :=
  isPolydiscAutomorphism_comp (isPolydiscAutomorphism_comp hσ hδ) hτ

lemma comp_comp_of_comp_eq_X (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) = g := by
  rw [comp_comp_eq_comp hσ hτ hg]
  simp_rw [h2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self g

lemma comp_apply_conjugate_eq (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (τu m) := by
  unfold conjugate
  rw [comp_comp_eq_comp hτ (isPolydiscAutomorphism_comp hσ hδ) (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m)]
  have e : (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i))) = δ := funext fun i => by
    rw [comp_comp_eq_comp hτ hσ (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)]
    simp_rw [h1]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
  rw [e]

lemma comp_comp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) := by
  rw [comp_comp_eq_comp hτ (isPolydiscAutomorphism_conjugate hσ hτ hδ) hg, comp_comp_eq_comp hδ hτ hg]
  congr 1
  funext m
  exact comp_apply_conjugate_eq hσ hτ h1 hδ m

lemma comp_conjugate_inverse_eq (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i) := by
  unfold conjugate
  rw [← comp_comp_eq_comp (isPolydiscAutomorphism_comp hσ hδ) hτ (hasBoundedCoeffs_of_isPolydiscAutomorphism hσ i), h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma eq_comp_comp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    δ i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i)) := by
  rw [comp_conjugate_inverse_eq hσ hτ h1 hδ, comp_comp_eq_comp hτ hσ (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)]
  simp_rw [h1]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm

lemma displacement_nonneg (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : 0 ≤ displacement δ := Real.iSup_nonneg fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

lemma supNorm_sub_X_le_displacement {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (i : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (δ i - X i) ≤ displacement δ := by
  unfold displacement
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove i

theorem displacement_conjugate_le {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : displacement (conjugate σ τu δ) ≤ displacement δ := by
  have hA := isPolydiscAutomorphism_conjugate hσ hτ hδ
  refine Real.iSup_le (fun m => ?_) (displacement_nonneg δ)
  have hX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, hasIntegralCoeffs_X m⟩
  refine supNorm_le_of_forall_norm_evalTsum_le hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isPolydiscAutomorphism hA m) hX) (displacement_nonneg δ) fun x hx => ?_
  set z : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (σ l) with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inOpenUnitPolydisc_evalTsum hσ hx
  set y : Fin j → P := fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum hδ hzD
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum x (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (τu m) := by
    unfold conjugate
    rw [evalTsum_comp (isPolydiscAutomorphism_comp hσ hδ) hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m)]
    congr 1
    funext i
    exact evalTsum_comp hσ hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)
  have e2 : x m = Desingularization.NonarchimedeanAnalysis.evalTsum z (τu m) := by
    rw [← evalTsum_comp hσ hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m), h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hA m) hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, e1, e2]
  refine (norm_evalTsum_sub_le_of_hasIntegralCoeffs (hτ.1 m).1 hyD hzD).trans ?_
  refine (pi_norm_le_iff_of_nonneg (displacement_nonneg δ)).2 fun i => ?_
  have e3 : (y - z) i = Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i - X i) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  rw [e3]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun l => (hzD l).le) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩)).trans
    (supNorm_sub_X_le_displacement i)

end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero.Conjugation
