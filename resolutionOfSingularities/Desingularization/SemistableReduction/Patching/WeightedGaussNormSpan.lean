import Desingularization.SemistableReduction.Patching.LogGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.WeightedGaussNorm
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.DeformationExtension
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem hasCenter_of_dominates {η : Desingularization.LogRegularModels.SeminormPoint k K} {ξ R₀ : Subalgebra k K} (hc : η.HasCenter ξ) (hd : Desingularization.LogRegularModels.Dominates ξ R₀) :
    η.HasCenter R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn (isUnitIn_of_le hd.1 hu)
  · intro hn hu
    have hmem : f ∈ Desingularization.LogRegularModels.nonUnits R₀ := ⟨hf, hn⟩
    exact (hd.2 hmem).2 hu

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  change x ∈ Submodule.span S T
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span S T).zero_mem
  | add _ _ _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
  | smul a y _ hy =>
    have e : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact (Submodule.span S T).smul_mem _ hy

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply Set.Subset.antisymm
  · have hle : Submodule.span S (Desingularization.LogRegularModels.spanIn R T) ≤ Submodule.span S T := by
      rw [Submodule.span_le]
      exact spanIn_mono h T
    exact hle
  · exact Submodule.span_mono (Submodule.subset_span (R := R))

section
variable {σ : Type} [Finite σ]

theorem toFun_le_weightedGaussNorm_of_mem {R : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.HasCenter R) {τ : K → MvPowerSeries σ K} (h0 : IsDeformation τ)
    (hk : PreservesCoeffs τ (R : Set K)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {g : K} (hg : g ∈ R) :
    w.v g ≤ weightedGaussNorm w.v r (τ g) := by
  have hle := coeff_mul_pow_degree_le_weightedGaussNorm (GaussNorm.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) (hk g hg) hr0 hr1 0
  rwa [coeff_zero_eq_constantCoeff_apply, h0 g, map_zero, pow_zero, mul_one] at hle

theorem weightedGaussNorm_weightedGaussNorm_eq_max {R : Subalgebra k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.HasCenter R) {τ : K → MvPowerSeries σ K} (h0 : IsDeformation τ)
    (hk : PreservesCoeffs τ (R : Set K)) (ε : σ → Bool) (grp : ∀ f, compExpand τ τ f = subst (logGroupLaw ε (1 : K)) (τ f))
    {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) {f : K} (hf : f ∈ R) :
    weightedGaussNorm (fun g => weightedGaussNorm w.v r (τ g)) r' (τ f) = weightedGaussNorm w.v (max r r') (τ f) := by
  have h := GaussNorm.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw
  have hm0 : 0 ≤ max r r' := le_max_of_le_left hr0
  have hm1 : max r r' ≤ 1 := max_le hr1 hr1'
  have hb : ∀ d, weightedGaussNorm w.v r (τ (coeff d (τ f))) * r' ^ d.degree ≤ 1 := fun d =>
    mul_le_one₀ (weightedGaussNorm_le_one h (hk _ (hk f hf d)) hr0 hr1) (pow_nonneg hr0' _) (pow_le_one₀ hr0' hr1')
  apply le_antisymm
  · apply weightedGaussNorm_le_of_forall_le
    intro d
    rcases (pow_nonneg hr0' d.degree).eq_or_lt with h0' | hpos
    · rw [← h0', mul_zero]
      exact weightedGaussNorm_nonneg h (hk f hf) hm0 hm1
    rw [← le_div_iff₀ hpos]
    apply weightedGaussNorm_le_of_forall_le
    intro d'
    rw [le_div_iff₀ hpos]
    have hs := coeff_subst_logGroupLaw_mul_le_weightedGaussNorm w hw ε (hk f hf) hr0 hr1 hr0' hr1' d' d
    rw [← grp f, coeff_compExpand_sumExponentEquiv] at hs
    rwa [mul_assoc]
  · apply weightedGaussNorm_le_of_forall_le
    intro e
    rcases le_total r r' with hrr | hrr
    · rw [max_eq_right hrr]
      calc w.v (coeff e (τ f)) * r' ^ e.degree ≤ weightedGaussNorm w.v r (τ (coeff e (τ f))) * r' ^ e.degree :=
            mul_le_mul_of_nonneg_right (toFun_le_weightedGaussNorm_of_mem hw h0 hk hr0 hr1 (hk f hf e)) (pow_nonneg hr0' _)
        _ ≤ _ := coeff_mul_pow_degree_le_weightedGaussNorm_of_bounded (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb e
    · rw [max_eq_left hrr]
      calc w.v (coeff e (τ f)) * r ^ e.degree ≤ weightedGaussNorm w.v r (τ f) := coeff_mul_pow_degree_le_weightedGaussNorm h (hk f hf) hr0 hr1 e
        _ = weightedGaussNorm w.v r (τ (coeff 0 (τ f))) * r' ^ (0 : σ →₀ ℕ).degree := by
            rw [coeff_zero_eq_constantCoeff_apply, h0 f, map_zero, pow_zero, mul_one]
        _ ≤ _ := coeff_mul_pow_degree_le_weightedGaussNorm_of_bounded (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb 0

end
end Desingularization.SemistableReduction.Cubes.WeightedGaussNorm
