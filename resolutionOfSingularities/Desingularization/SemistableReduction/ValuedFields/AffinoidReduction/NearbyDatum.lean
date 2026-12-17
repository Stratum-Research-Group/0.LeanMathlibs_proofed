import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.UltrametricNormEstimates
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence (lift_mul lift_add lift_sum lift_one hasBoundedCoeffs_lift supNorm_lift coeff_lift_map)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : ExtensionKind}

noncomputable def nearbyComparisonMap (Y : ChartDatum p η t j hj κ) (f : series n Y.P₀) : P := by
  classical exact if h : IsBounded f then Y.ξ ⟨f, (Y.O_eq f).2 h⟩ else 0

variable (Y : ChartDatum p η t j hj κ)

lemma lift_of (f : Y.O) : nearbyComparisonMap Y f = Y.ξ f := by
  classical
  rw [nearbyComparisonMap, dif_pos ((Y.O_eq f).1 f.2)]

lemma lift_add {f g : series n Y.P₀} (hf : IsBounded f) (hg : IsBounded g) : nearbyComparisonMap Y (f + g) = nearbyComparisonMap Y f + nearbyComparisonMap Y g := by
  classical
  rw [nearbyComparisonMap, nearbyComparisonMap, nearbyComparisonMap, dif_pos (hasBoundedCoeffs_add hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_add]; rfl

lemma lift_sub {f g : series n Y.P₀} (hf : IsBounded f) (hg : IsBounded g) : nearbyComparisonMap Y (f - g) = nearbyComparisonMap Y f - nearbyComparisonMap Y g := by
  classical
  rw [nearbyComparisonMap, nearbyComparisonMap, nearbyComparisonMap, dif_pos (hasBoundedCoeffs_sub hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_sub]; rfl

lemma lift_mul {f g : series n Y.P₀} (hf : IsBounded f) (hg : IsBounded g) : nearbyComparisonMap Y (f * g) = nearbyComparisonMap Y f * nearbyComparisonMap Y g := by
  classical
  rw [nearbyComparisonMap, nearbyComparisonMap, nearbyComparisonMap, dif_pos (hasBoundedCoeffs_mul hf hg), dif_pos hf, dif_pos hg, ← map_mul]; rfl

lemma lift_pow {f : series n Y.P₀} (hf : IsBounded f) (m : ℕ) : nearbyComparisonMap Y (f ^ m) = nearbyComparisonMap Y f ^ m := by
  classical
  rw [nearbyComparisonMap, nearbyComparisonMap, dif_pos (hasBoundedCoeffs_pow hf m), dif_pos hf, ← map_pow]; rfl

lemma lift_one : nearbyComparisonMap Y 1 = 1 := by
  classical
  rw [nearbyComparisonMap, dif_pos hasBoundedCoeffs_one, ← map_one Y.ξ]; rfl

lemma lift_zero : nearbyComparisonMap Y 0 = 0 := by
  classical
  rw [nearbyComparisonMap, dif_pos hasBoundedCoeffs_zero, ← map_zero Y.ξ]; rfl

lemma norm_lift {f : series n Y.P₀} (hf : IsBounded f) : ‖nearbyComparisonMap Y f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  classical
  rw [nearbyComparisonMap, dif_pos hf, Y.ξ_iso]

lemma lift_sum {ι : Type*} (s : Finset ι) (f : ι → series n Y.P₀) (h : ∀ i, IsBounded (f i)) :
    nearbyComparisonMap Y (∑ i ∈ s, f i) = ∑ i ∈ s, nearbyComparisonMap Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add Y (h a) (hasBoundedCoeffs_sum _ _ fun i _ => h i), ih]

lemma hasBoundedCoeffs_of_integral {σ : Type} {E : Type u} [NormedField E] {f : MvPowerSeries σ E}
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : IsBounded f := ⟨1, h⟩

structure NearbyDatum where
  d : ℕ
  bas : Fin d → series j Y.P₀
  hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0
  hint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas i)
  hspan : ∀ f : series j Y.P₀, IsBounded f → ∃ c : Fin d → series j Y.P₀, (∀ i, IsBounded (c i)) ∧
    f = ∑ i, subst Y.w₀ (c i) * bas i
  horth : ∀ c : Fin d → series j Y.P₀, (∀ i, IsBounded (c i)) → ∀ i,
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst Y.w₀ (c i') * bas i')
  e : ℕ
  c : ℝ
  hc : c < 1
  hrad : ∀ f : series j Y.P₀, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j Y.P₀, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f ^ p ^ e - subst Y.w₀ g) ≤ c
  hsub : ∀ g : series j Y.P₀, IsBounded g → IsBounded (subst Y.w₀ g : series j Y.P₀) ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst Y.w₀ g : series j Y.P₀) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g

variable {Y} (D : NearbyDatum Y)
include D

noncomputable def baseField (g : series j Y.P₀) : P := nearbyComparisonMap Y (chartLift hj (subst Y.w₀ g))

noncomputable def bound (i : Fin D.d) : P := nearbyComparisonMap Y (chartLift hj (D.bas i))

lemma hasSubst_generator : HasSubst Y.w₀ := hasSubst_of_constantCoeff_zero fun m => (D.hw m).2

lemma shift_mul (f g : series j Y.P₀) : (subst Y.w₀ (f * g) : series j Y.P₀) = subst Y.w₀ f * subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_generator D), map_mul]

lemma shift_add (f g : series j Y.P₀) : (subst Y.w₀ (f + g) : series j Y.P₀) = subst Y.w₀ f + subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_generator D), map_add]

lemma shift_one : (subst Y.w₀ (1 : series j Y.P₀) : series j Y.P₀) = 1 := by
  rw [← coe_substAlgHom (hasSubst_generator D), map_one]

lemma hasBoundedCoeffs_lift {g : series j Y.P₀} (hg : IsBounded g) : IsBounded (chartLift hj (subst Y.w₀ g : series j Y.P₀)) :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (D.hsub g hg).1

lemma mem_closedBall {g : series j Y.P₀} (hg : IsBounded g) : baseField g ∈ Y.T.K' := by
  have h := Y.K'_O ⟨_, (Y.O_eq _).2 (hasBoundedCoeffs_lift D hg)⟩ g hg rfl
  rwa [← lift_of] at h

lemma norm_le_one_of_mem_closedBall {g : series j Y.P₀} (hg : IsBounded g) : ‖baseField g‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
  rw [baseField, norm_lift Y (hasBoundedCoeffs_lift D hg), supNorm_lift hj (D.hsub g hg).1, (D.hsub g hg).2]

lemma mul_mem_closedBall {f g : series j Y.P₀} (hf : IsBounded f) (hg : IsBounded g) : baseField (f * g) = baseField f * baseField g := by
  rw [baseField, baseField, baseField, shift_mul D, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_mul, lift_mul Y (hasBoundedCoeffs_lift D hf) (hasBoundedCoeffs_lift D hg)]

lemma add_mem_closedBall {f g : series j Y.P₀} (hf : IsBounded f) (hg : IsBounded g) : baseField (f + g) = baseField f + baseField g := by
  rw [baseField, baseField, baseField, shift_add D, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_add, lift_add Y (hasBoundedCoeffs_lift D hf) (hasBoundedCoeffs_lift D hg)]

lemma zero_mem_closedBall : baseField (Y := Y) (hj := hj) 0 = 0 := by
  rw [baseField, ← coe_substAlgHom (hasSubst_generator D), map_zero, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_zero, lift_zero]

lemma neg_mem_closedBall {f : series j Y.P₀} (hf : IsBounded f) : baseField (-f) = -baseField f := by
  have h := add_mem_closedBall D (hasBoundedCoeffs_neg hf) hf
  rw [neg_add_cancel, zero_mem_closedBall D] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma one_mem_closedBall : baseField (Y := Y) (hj := hj) 1 = 1 := by
  rw [baseField, shift_one D, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_one, lift_one]

lemma norm_basis_le (i : Fin D.d) : ‖bound D i‖ ≤ 1 := by
  rw [bound, norm_lift Y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hasBoundedCoeffs_of_integral (D.hint i))), supNorm_lift hj (hasBoundedCoeffs_of_integral (D.hint i))]
  exact supNorm_le zero_le_one (D.hint i)

lemma sum_closedBall_smul_basis (c : Fin D.d → series j Y.P₀) (hc : ∀ i, IsBounded (c i)) :
    ∑ i, baseField (c i) * bound D i = nearbyComparisonMap Y (chartLift hj (∑ i, subst Y.w₀ (c i) * D.bas i)) := by
  rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_sum, lift_sum Y _ _ fun i => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_integral (D.hint i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.lift_mul, lift_mul Y (hasBoundedCoeffs_lift D (hc i)) (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hasBoundedCoeffs_of_integral (D.hint i)))]; rfl

lemma lift_comp_eq {f : series j Y.P₀} (hf : IsBounded f) : ∃ c : Fin D.d → series j Y.P₀, (∀ i, IsBounded (c i)) ∧
    nearbyComparisonMap Y (chartLift hj f) = ∑ i, baseField (c i) * bound D i := by
  obtain ⟨c, hc, rfl⟩ := D.hspan f hf
  exact ⟨c, hc, (sum_closedBall_smul_basis D c hc).symm⟩

lemma isOrthogonal_algebra (c : Fin D.d → series j Y.P₀) (hc : ∀ i, IsBounded (c i)) (i : Fin D.d) :
    ‖baseField (c i)‖ ≤ ‖∑ i', baseField (c i') * bound D i'‖ := by
  have hb : IsBounded (∑ i', subst Y.w₀ (c i') * D.bas i') :=
    hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_integral (D.hint i))
  rw [sum_closedBall_smul_basis D c hc, norm_lift Y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj hb), supNorm_lift hj hb, norm_le_one_of_mem_closedBall D (hc i)]
  exact D.horth c hc i

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.NearbyData
