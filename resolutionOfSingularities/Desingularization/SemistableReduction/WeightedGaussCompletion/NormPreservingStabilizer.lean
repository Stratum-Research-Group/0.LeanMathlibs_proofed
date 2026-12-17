import Desingularization.SemistableReduction.AdditivePolynomials.IntegralClassesAndOrbits
import Desingularization.CompleteValuedFields.RestrictedSeriesEval
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NormPreservingStabilizer

lemma completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma evalAt_C (z : Fin m → P) (a : P) : Desingularization.NonarchimedeanAnalysis.evalTsum z (C a : MvPowerSeries (Fin m) P) = a := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI; rw [coeff_C, if_neg hI, zero_mul]

lemma isRestr_sum_smul {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries (Fin m) P)
    (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (F a)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ a, c a • F a) := by
  intro ε hε
  have hfin : ∀ a, {I | ε / (‖c a‖ + 1) ≤ ‖coeff I (F a)‖}.Finite := fun a =>
    hF a _ (div_pos hε (by positivity))
  refine (Set.finite_iUnion hfin).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_sum, map_smul, smul_eq_mul] at hI
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · simp [Finset.univ_eq_empty] at hI; linarith
  obtain ⟨a, -, ha⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    (fun a => c a * coeff I (F a))
  refine Set.mem_iUnion.2 ⟨a, ?_⟩
  simp only [Set.mem_ofPred_eq]
  have h1 := hI.trans ha
  rw [norm_mul] at h1
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (c a), norm_nonneg (coeff I (F a))]

lemma evalAt_sum_smul [CompleteSpace P] {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries (Fin m) P)
    (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (F a)) (z : Fin m → P) (hz : ∀ l, ‖z l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ a, c a • F a) = ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum z (F a) := by
  simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.evalTsum_eq_tsum, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun a _ => ?_)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← tsum_mul_left]; congr 1; funext I; ring
  · simpa [mul_assoc] using (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.summable_coeff_mul_monomialEval (hF a) z hz).mul_left (c a)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma norm_apply_of_inG {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (a : P) : ‖g a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have h := hg a ha
  have : g a = (g a - a) + a := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

lemma trivialOnGraded_one : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (1 : P ≃ₐ[k] P) := fun a ha => by simpa using norm_pos_iff.2 ha

lemma trivialOnGraded_mul {g h : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (hh : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded h) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded (g * h) := by
  intro a ha
  have hha : h a ≠ 0 := by simpa using ha
  rw [AlgEquiv.mul_apply]
  have : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (hh a ha))
  rw [← norm_apply_of_inG hh a]; exact hg _ hha

lemma trivialOnGraded_inv {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g⁻¹ := by
  intro a ha
  rw [AlgEquiv.aut_inv]
  set b := g.symm a
  have hb : b ≠ 0 := by simpa [b] using ha
  have hgb : g b = a := by simp [b]
  have hn : ‖b‖ = ‖a‖ := by rw [← hgb, norm_apply_of_inG hg]
  rw [← hn, ← norm_neg, neg_sub, ← hgb]
  · exact hg b hb

variable {n : ℕ} (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)

lemma preservesSupNorm_one : PreservesSupNorm Φ (1 : P ≃ₐ[k] P) := fun r c h => by simp

lemma preservesSupNorm_mul {g h : P ≃ₐ[k] P} (hg : PreservesSupNorm Φ g) (hh : PreservesSupNorm Φ h) : PreservesSupNorm Φ (g * h) := by
  intro r c hr
  simp only [AlgEquiv.mul_apply]
  rw [hg r (fun s => h (c s)) hr, hh r c hr]

lemma preservesSupNorm_inv {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Φ g) : PreservesSupNorm Φ g⁻¹ := by
  intro r c hr
  rw [AlgEquiv.aut_inv]
  have := hg r (fun s => g.symm (c s)) hr
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

def normPreservingStabilizer {j : ℕ} (τ : Fin j → P) : Subgroup (P ≃ₐ[k] P) where
  carrier := {g | TrivialOnGraded g ∧ PreservesSupNorm Φ g ∧ ∀ m, g (τ m) = τ m}
  mul_mem' := fun {g h} hg hh => ⟨trivialOnGraded_mul hg.1 hh.1, preservesSupNorm_mul Φ hg.2.1 hh.2.1,
    fun m => by rw [AlgEquiv.mul_apply, hh.2.2 m, hg.2.2 m]⟩
  one_mem' := ⟨trivialOnGraded_one, preservesSupNorm_one Φ, fun m => rfl⟩
  inv_mem' := fun {g} hg => ⟨trivialOnGraded_inv hg.1, preservesSupNorm_inv Φ hg.2.1,
    fun m => by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hg.2.2 m]⟩

end
end Desingularization.SemistableReduction.AdditivePolynomials.NormPreservingStabilizer
