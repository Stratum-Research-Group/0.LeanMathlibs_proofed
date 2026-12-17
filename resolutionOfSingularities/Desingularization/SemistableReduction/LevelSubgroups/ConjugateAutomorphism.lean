import Desingularization.SemistableReduction.LevelSubgroups.PolydiscAutomorphismEvaluation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries.Conjugation
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def conjugate (σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i)) (τu m)

lemma isBdd_of_isAut {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A m) := ⟨1, (hA.1 m).1⟩

variable {σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma isAut_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (conjugate σ τu δ) :=
  isAut_cmp (isAut_cmp hσ hδ) hτ

lemma cmp_cmp_cancel (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) = g := by
  rw [cmp_cmp hσ hτ hg]
  simp_rw [h2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self g

lemma cmp_apply_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (τu m) := by
  unfold conjugate
  rw [cmp_cmp hτ (isAut_cmp hσ hδ) (isBdd_of_isAut hτ m)]
  have e : (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i))) = δ := funext fun i => by
    rw [cmp_cmp hτ hσ (isBdd_of_isAut hδ i)]
    simp_rw [h1]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
  rw [e]

lemma cmp_cmp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) := by
  rw [cmp_cmp hτ (isAut_conjugate hσ hτ hδ) hg, cmp_cmp hδ hτ hg]
  congr 1
  funext m
  exact cmp_apply_conjugate hσ hτ h1 hδ m

lemma cmp_conjugate_inverse (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i) := by
  unfold conjugate
  rw [← cmp_cmp (isAut_cmp hσ hδ) hτ (isBdd_of_isAut hσ i), h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma eq_cmp_cmp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    δ i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i)) := by
  rw [cmp_conjugate_inverse hσ hτ h1 hδ, cmp_cmp hτ hσ (isBdd_of_isAut hδ i)]
  simp_rw [h1]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm

lemma displacementNorm_nonneg (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : 0 ≤ displacementNorm δ := Real.iSup_nonneg fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

lemma supN_sub_X_le_displacementNorm {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (i : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (δ i - X i) ≤ displacementNorm δ := by
  unfold displacementNorm
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove i

theorem displacementNorm_conjugate_le {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : displacementNorm (conjugate σ τu δ) ≤ displacementNorm δ := by
  have hA := isAut_conjugate hσ hτ hδ
  refine Real.iSup_le (fun m => ?_) (displacementNorm_nonneg δ)
  have hX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, isInt_X m⟩
  refine supN_le_of_forall_norm_evalAt_le hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_of_isAut hA m) hX) (displacementNorm_nonneg δ) fun x hx => ?_
  set z : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (σ l) with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inD_evalAt_of_isAut hσ hx
  set y : Fin j → P := fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inD_evalAt_of_isAut hδ hzD
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum x (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (τu m) := by
    unfold conjugate
    rw [evalAt_cmp_of_isAut (isAut_cmp hσ hδ) hx (isBdd_of_isAut hτ m)]
    congr 1
    funext i
    exact evalAt_cmp_of_isAut hσ hx (isBdd_of_isAut hδ i)
  have e2 : x m = Desingularization.NonarchimedeanAnalysis.evalTsum z (τu m) := by
    rw [← evalAt_cmp_of_isAut hσ hx (isBdd_of_isAut hτ m), h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (isBdd_of_isAut hA m) hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, e1, e2]
  refine (norm_evalAt_sub_evalAt_le_of_isInt (hτ.1 m).1 hyD hzD).trans ?_
  refine (pi_norm_le_iff_of_nonneg (displacementNorm_nonneg δ)).2 fun i => ?_
  have e3 : (y - z) i = Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i - X i) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (isBdd_of_isAut hδ i) ⟨1, isInt_X i⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  rw [e3]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun l => (hzD l).le) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_of_isAut hδ i) ⟨1, isInt_X i⟩)).trans
    (supN_sub_X_le_displacementNorm i)

end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries.Conjugation
