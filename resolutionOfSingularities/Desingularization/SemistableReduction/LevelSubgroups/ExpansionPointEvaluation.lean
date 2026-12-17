import Desingularization.SemistableReduction.LevelSubgroups.RestrictFiberSums
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

theorem sum_smul_expansion_eq_zero_of_sum_mul_eq_zero (Y : LevelData p η t j hj κ)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {r : ℕ} (C : Fin r → P) (h : Fin r → Y.S.M) (hC : ∀ s, C s ∈ Y.Kj)
    (h0 : ∑ s, C s * η (h s) = 0) : ∑ s, C s • Y.Hj.ex (h s) = 0 := by
  set xc : Fin r → Y.KKj := fun s => ⟨C s, Y.Kj_le (hC s)⟩
  set xe : Fin r → Y.KKj := fun s => ⟨η (h s), hT2 (h s)⟩
  have w0 : (∑ s, xc s * xe s : Y.KKj) = 0 := Subtype.ext (by push_cast; exact h0)
  have e1 : ∑ s, Y.tayj (xc s) * Y.S.Φ (h s) = 0 := by
    have := congrArg Y.tayj w0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hT1 (h s) (xe s) rfl]
  have e2 : ∑ s, C s • restrictToFrameVariables (j := j) (Y.S.Φ (h s)) = 0 := by
    have := congrArg (restrictToFrameVariables (j := j)) e1
    have hz : restrictToFrameVariables (j := j) (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = 0 := by ext I; rfl
    rw [hz] at this
    rw [← this]
    ext I
    rw [map_sum, coeff_restrictFiber, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← coeff_restrictFiber, restrictFiber_mul_of_varsSubset (hT3 (xc s) (hC s)), Y.tayj_c, map_smul]
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  have e3 : ∑ s, C s • Ψ (h s) = 0 := by
    ext I
    rw [map_sum, map_zero]
    have := congrArg (coeff (Finsupp.mapDomain e I)) e2
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, hΨ]
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, C s • Y.Hj.ex (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBdd_hull_expansion Y (h s))
  have e4 : subst cc (∑ s, C s • Y.Hj.ex (h s)) = 0 := by
    rw [subst_sum_smul hcc0]; simp_rw [hccΨ]; exact e3
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hGb ?_
  rw [← supN_subst_of_isAut hcc hcc0 hGb, e4, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

theorem exists_point_evalAt_expansion_eq_evalAt_embedding (Y : LevelData p η t j hj κ) {z : Fin (n - j) → P} (hz : ∀ l, ‖z l‖ < 1) :
    ∃ b₀ : Fin n → P, (∀ m, ‖b₀ m‖ < 1) ∧ (∀ m : Fin j, b₀ (Fin.castLE hj m) = 0) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum b₀ (Y.S.Φ h) := by
  have := completeSpace_of_levelData Y
  obtain ⟨e, Ψ, ⟨cc, hcc, hcc0, hccΨ⟩, hΨ⟩ := Y.Hj_over
  obtain ⟨G, hG, hG1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one cc (isIntegralSubst_of_isAut hcc hcc0) (norm_det_linearPart_eq_one_of_isAut hcc)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hGint : ∀ l, IsCoeffNormLeOne (G l) := fun l I => hG.1 l I
  set z' : Fin (n - j) → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum z (G l) with hz'def
  have hz' : ∀ l, ‖z' l‖ < 1 := fun l =>
    lt_of_le_of_lt (norm_evalAt_le_of_constantCoeff_eq_zero (hG.2 l) (hGint l) hρ0 hρ1.le hρ) hρ1
  have hccint : ∀ l, IsCoeffNormLeOne (cc l) := fun l I => (hcc.1 l).1 I
  have hzz : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum z' (cc l)) = z := by
    funext l
    rw [hz'def, ← evalAt_subst hG.2 hGint hz ((hcc.1 l).1.hasBoundedCoeffs),
      ← subst_X (R := P) (hasSubst_of_constantCoeff_zero hcc0) l, hG1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  have hg : Function.Injective (Subtype.val ∘ e : Fin (n - j) → Fin n) :=
    Subtype.val_injective.comp e.injective
  refine ⟨Function.extend (Subtype.val ∘ e) z' 0, fun m => ?_, fun m => ?_, fun h => ?_⟩
  · by_cases hm : ∃ x, (Subtype.val ∘ e) x = m
    · obtain ⟨x, rfl⟩ := hm; rw [hg.extend_apply]; exact hz' x
    · rw [Function.extend_apply' _ _ _ hm]; simp
  · rw [Function.extend_apply']
    · rfl
    · rintro ⟨x, hx⟩
      have h1 := (e x).2
      have h2 : ((Subtype.val ∘ e) x : ℕ) = (Fin.castLE hj m : ℕ) := by rw [hx]
      simp at h2; omega
  · rw [evalAt_extend_zero hg, ← hzz, ← evalAt_subst hcc0 hccint hz' (isBdd_hull_expansion Y h), hccΨ]
    congr 1
    ext I
    rw [hΨ, coeff_restrictFiber, ← Finsupp.mapDomain_comp]
    rfl

end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
