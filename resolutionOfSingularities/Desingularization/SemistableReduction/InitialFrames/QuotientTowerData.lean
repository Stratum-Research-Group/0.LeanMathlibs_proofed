import Desingularization.SemistableReduction.InitialFrames.UltrametricNormBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame (extendVars_mul extendVars_add extendVars_sum extendVars_one isBdd_extendVars supN_extendVars coeff_mapDomain_castLE_extendVars)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : DiscQuotientKind}

noncomputable def seriesEvaluationOrZero (Y : LevelData p η t j hj κ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) : P := by
  classical exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f then Y.ξ ⟨f, (Y.O_eq f).2 h⟩ else 0

variable (Y : LevelData p η t j hj κ)

lemma seriesEvaluationOrZero_boundedSeries (f : Y.O) : seriesEvaluationOrZero Y f = Y.ξ f := by
  classical
  rw [seriesEvaluationOrZero, dif_pos ((Y.O_eq f).1 f.2)]

lemma seriesEvaluationOrZero_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : seriesEvaluationOrZero Y (f + g) = seriesEvaluationOrZero Y f + seriesEvaluationOrZero Y g := by
  classical
  rw [seriesEvaluationOrZero, seriesEvaluationOrZero, seriesEvaluationOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_add]; rfl

lemma seriesEvaluationOrZero_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : seriesEvaluationOrZero Y (f - g) = seriesEvaluationOrZero Y f - seriesEvaluationOrZero Y g := by
  classical
  rw [seriesEvaluationOrZero, seriesEvaluationOrZero, seriesEvaluationOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_sub]; rfl

lemma seriesEvaluationOrZero_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : seriesEvaluationOrZero Y (f * g) = seriesEvaluationOrZero Y f * seriesEvaluationOrZero Y g := by
  classical
  rw [seriesEvaluationOrZero, seriesEvaluationOrZero, seriesEvaluationOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg), dif_pos hf, dif_pos hg, ← map_mul]; rfl

lemma seriesEvaluationOrZero_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : ℕ) : seriesEvaluationOrZero Y (f ^ m) = seriesEvaluationOrZero Y f ^ m := by
  classical
  rw [seriesEvaluationOrZero, seriesEvaluationOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf m), dif_pos hf, ← map_pow]; rfl

lemma seriesEvaluationOrZero_one : seriesEvaluationOrZero Y 1 = 1 := by
  classical
  rw [seriesEvaluationOrZero, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]; rfl

lemma seriesEvaluationOrZero_zero : seriesEvaluationOrZero Y 0 = 0 := by
  classical
  rw [seriesEvaluationOrZero, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]; rfl

lemma norm_seriesEvaluationOrZero {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖seriesEvaluationOrZero Y f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  rw [seriesEvaluationOrZero, dif_pos hf, Y.ξ_iso]

lemma seriesEvaluationOrZero_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) (h : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    seriesEvaluationOrZero Y (∑ i ∈ s, f i) = ∑ i ∈ s, seriesEvaluationOrZero Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seriesEvaluationOrZero_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesEvaluationOrZero_add Y (h a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => h i), ih]

lemma isBounded_of_norm_coeff_le_one {σ : Type} {E : Type u} [NormedField E] {f : MvPowerSeries σ E}
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

structure QuotientTowerData where
  d : ℕ
  bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀
  hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0
  hint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    f = ∑ i, subst Y.w₀ (c i) * bas i
  horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
    Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst Y.w₀ (c i') * bas i')
  e : ℕ
  c : ℝ
  hc : c < 1
  hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst Y.w₀ g) ≤ c
  hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = Desingularization.NonarchimedeanAnalysis.supNorm g

variable {Y} (D : QuotientTowerData Y)
include D

noncomputable def subringElement (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := seriesEvaluationOrZero Y (extendVars hj (subst Y.w₀ g))

noncomputable def basisElement (i : Fin D.d) : P := seriesEvaluationOrZero Y (extendVars hj (D.bas i))

lemma hasSubst_initialLevelSeries : HasSubst Y.w₀ := hasSubst_of_constantCoeff_zero fun m => (D.hw m).2

lemma subst_initialLevelSeries_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f * g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f * subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_initialLevelSeries D), map_mul]

lemma subst_initialLevelSeries_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f + g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f + subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_initialLevelSeries D), map_add]

lemma subst_initialLevelSeries_one : (subst Y.w₀ (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [← coe_substAlgHom (hasSubst_initialLevelSeries D), map_one]

lemma isBounded_extendVars_subst_initialLevelSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀)) :=
  isBdd_extendVars hj (D.hsub g hg).1

lemma subringElement_mem_coeffField {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : subringElement g ∈ Y.T.K' := by
  have h := Y.K'_O ⟨_, (Y.O_eq _).2 (isBounded_extendVars_subst_initialLevelSeries D hg)⟩ g hg rfl
  rwa [← seriesEvaluationOrZero_boundedSeries] at h

lemma norm_subringElement {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖subringElement g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [subringElement, norm_seriesEvaluationOrZero Y (isBounded_extendVars_subst_initialLevelSeries D hg), supN_extendVars hj (D.hsub g hg).1, (D.hsub g hg).2]

lemma subringElement_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : subringElement (f * g) = subringElement f * subringElement g := by
  rw [subringElement, subringElement, subringElement, subst_initialLevelSeries_mul D, extendVars_mul, seriesEvaluationOrZero_mul Y (isBounded_extendVars_subst_initialLevelSeries D hf) (isBounded_extendVars_subst_initialLevelSeries D hg)]

lemma subringElement_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : subringElement (f + g) = subringElement f + subringElement g := by
  rw [subringElement, subringElement, subringElement, subst_initialLevelSeries_add D, extendVars_add, seriesEvaluationOrZero_add Y (isBounded_extendVars_subst_initialLevelSeries D hf) (isBounded_extendVars_subst_initialLevelSeries D hg)]

lemma subringElement_zero : subringElement (Y := Y) (hj := hj) 0 = 0 := by
  rw [subringElement, ← coe_substAlgHom (hasSubst_initialLevelSeries D), map_zero, Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.extendVars_zero, seriesEvaluationOrZero_zero]

lemma subringElement_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : subringElement (-f) = -subringElement f := by
  have h := subringElement_add D (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf) hf
  rw [neg_add_cancel, subringElement_zero D] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma subringElement_one : subringElement (Y := Y) (hj := hj) 1 = 1 := by
  rw [subringElement, subst_initialLevelSeries_one D, extendVars_one, seriesEvaluationOrZero_one]

lemma norm_basisElement_le_one (i : Fin D.d) : ‖basisElement D i‖ ≤ 1 := by
  rw [basisElement, norm_seriesEvaluationOrZero Y (isBdd_extendVars hj (isBounded_of_norm_coeff_le_one (D.hint i))), supN_extendVars hj (isBounded_of_norm_coeff_le_one (D.hint i))]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (D.hint i)

lemma sum_subringElement_mul_basisElement (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) :
    ∑ i, subringElement (c i) * basisElement D i = seriesEvaluationOrZero Y (extendVars hj (∑ i, subst Y.w₀ (c i) * D.bas i)) := by
  rw [extendVars_sum, seriesEvaluationOrZero_sum Y _ _ fun i => isBdd_extendVars hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (isBounded_of_norm_coeff_le_one (D.hint i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extendVars_mul, seriesEvaluationOrZero_mul Y (isBounded_extendVars_subst_initialLevelSeries D (hc i)) (isBdd_extendVars hj (isBounded_of_norm_coeff_le_one (D.hint i)))]; rfl

lemma exists_seriesEvaluationOrZero_extendVars_eq_sum {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    seriesEvaluationOrZero Y (extendVars hj f) = ∑ i, subringElement (c i) * basisElement D i := by
  obtain ⟨c, hc, rfl⟩ := D.hspan f hf
  exact ⟨c, hc, (sum_subringElement_mul_basisElement D c hc).symm⟩

lemma norm_subringElement_le_norm_sum_mul_basisElement (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) (i : Fin D.d) :
    ‖subringElement (c i)‖ ≤ ‖∑ i', subringElement (c i') * basisElement D i'‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', subst Y.w₀ (c i') * D.bas i') :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (isBounded_of_norm_coeff_le_one (D.hint i))
  rw [sum_subringElement_mul_basisElement D c hc, norm_seriesEvaluationOrZero Y (isBdd_extendVars hj hb), supN_extendVars hj hb, norm_subringElement D (hc i)]
  exact D.horth c hc i

end
end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
