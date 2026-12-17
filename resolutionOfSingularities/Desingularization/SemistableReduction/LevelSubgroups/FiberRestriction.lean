import Desingularization.SemistableReduction.LevelSubgroups.BoundedHasseDerivatives
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem supNorm_le_supNorm_subst_of_isAutomorphism {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0)
    {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) : Desingularization.NonarchimedeanAnalysis.supNorm G ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst c G) := by
  obtain ⟨σ', hσA, _, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hc
  obtain ⟨ρ1, h10, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hc
  obtain ⟨ρ2, h20, h21, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσA
  have hA1' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left ρ1 ρ2)
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  have hcG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c G) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA1' hρ0 hρ1.le hG
  have h3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c G) = G := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA2' hA1' hρ0 hρ1 hG, funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  calc Desingularization.NonarchimedeanAnalysis.supNorm G = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c G)) := by rw [h3]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp c G) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA2' hρ0 hρ1.le hcG

end

section
variable {σ : Type} {E : Type u} [NormedField E]

lemma isBoundedCoeff_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  obtain hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, fun I => ?_⟩
  have h0 : 0 ≤ ∑ I ∈ hfin.toFinset, ‖coeff I f‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have : I ∈ hfin.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) this
    linarith
  · push Not at hI; linarith

lemma eval_zero_eq_constantCoeff (f : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → E) f = constantCoeff f := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
      by_contra hc; push Not at hc; exact hI (Finsupp.ext hc)
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [hi]), mul_zero]

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P] {Q : Type u} [NormedField Q]

lemma mapDomain_val_apply_of_lt (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) {i : Fin n} (hi : (i : ℕ) < j) :
    Finsupp.mapDomain Subtype.val I i = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨x, rfl⟩; exact absurd x.2 (not_le.2 hi)

lemma restrictFiber_mul_of_varsSubset {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    restrictToFrameVariables (j := j) (f * g) = constantCoeff f • restrictToFrameVariables (j := j) g := by
  classical
  ext I
  rw [MvPowerSeries.coeff_smul]
  show coeff (Finsupp.mapDomain Subtype.val I) (f * g) = _ * coeff (Finsupp.mapDomain Subtype.val I) g
  rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · simp
  · rintro ⟨K, M⟩ hKM hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hKM
    simp only at hKM
    by_cases hK : coeff K f = 0
    · rw [hK, zero_mul]
    · exfalso; apply hne
      have hK0 : K = 0 := by
        ext i
        by_cases hi : i ∈ K.support
        · have hb := hf K hK i hi
          have : K i ≤ Finsupp.mapDomain Subtype.val I i := by
            rw [← hKM, Finsupp.add_apply]; omega
          rw [mapDomain_val_apply_of_lt I hb] at this
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · simpa using hi
      subst hK0; rw [zero_add] at hKM; rw [hKM]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

lemma fiberAt_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictFiberAt hj 0 F = restrictToFrameVariables (j := j) F := by
  ext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (frameCoeff hj F I) = coeff (Finsupp.mapDomain Subtype.val I) F
  rw [eval_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) F = _
  rw [Finsupp.mapDomain_zero, zero_add]

lemma restrictFiber_map (φ : P →+* Q) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : restrictToFrameVariables (j := j) (map φ F) = map φ (restrictToFrameVariables (j := j) F) := by
  ext I; rfl

lemma exists_mapDomain_castLE_eq {I : Fin n →₀ ℕ} (hI : ∀ m ∈ I.support, (m : ℕ) < j) :
    ∃ d : Fin j →₀ ℕ, Finsupp.mapDomain (Fin.castLE hj) d = I := by
  refine ⟨Finsupp.comapDomain (Fin.castLE hj) I (Fin.castLE_injective hj).injOn, ?_⟩
  apply Finsupp.mapDomain_comapDomain _ (Fin.castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma prod_X_castLE_pow (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C_apply]
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), ih, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.prod_single_index (by simp), X_pow_eq,
      monomial_mul_monomial, one_mul, add_comm]

open Classical in
lemma coeff_extendVars (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) : coeff I (extendVars hj g) =
    if h : ∃ d, Finsupp.mapDomain (Fin.castLE hj) d = I then coeff h.choose g else 0 := by
  classical
  have hs : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
    hasSubst_of_constantCoeff_zero (fun m => by simp)
  unfold extendVars
  rw [coeff_subst hs]
  simp_rw [prod_X_castLE_pow hj, coeff_monomial]
  split_ifs with h
  · rw [finsum_eq_single _ h.choose]
    · rw [if_pos h.choose_spec.symm, smul_eq_mul, mul_one]
    · intro d hd
      rw [if_neg, smul_zero]
      intro hI; apply hd
      exact Finsupp.mapDomain_injective (Fin.castLE_injective hj) (hI.symm.trans h.choose_spec.symm)
  · refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [if_neg (fun hI => h ⟨d, hI.symm⟩), smul_zero]

lemma extendVars_map_fiberCoeff (φ : P →+* Q) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    extendVars hj (map φ (frameCoeff hj F 0)) = map φ F := by
  ext I
  rw [coeff_extendVars, coeff_map]
  split_ifs with h
  · rw [coeff_map]
    congr 1
    show coeff (Finsupp.mapDomain (Fin.castLE hj) h.choose + Finsupp.mapDomain Subtype.val 0) F = _
    rw [Finsupp.mapDomain_zero, add_zero, h.choose_spec]
  · by_cases hc : coeff I F = 0
    · rw [hc, map_zero]
    · exact absurd (exists_mapDomain_castLE_eq hj (fun m hm => hF I hc m hm)) h

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
