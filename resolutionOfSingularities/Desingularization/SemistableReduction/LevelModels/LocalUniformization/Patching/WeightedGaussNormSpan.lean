import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.FormalGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem hasCenter_of_dominates {η : SeminormPoint vk K} {ξ R₀ : Subalgebra vk.integer K} (hc : η.HasCenter ξ) (hd : Dominates ξ R₀) :
    η.HasCenter R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn (isUnitIn_of_le hd.1 hu)
  · intro hn hu
    have hmem : f ∈ nonunitsIn R₀ := ⟨hf, hn⟩
    exact (hd.2 hmem).2 hu

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span R T ⊆ span S T := by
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

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span S (span R T) = span S T := by
  apply Set.Subset.antisymm
  · have hle : Submodule.span S (span R T) ≤ Submodule.span S T := by
      rw [Submodule.span_le]
      exact span_subset_span_of_le h T
    exact hle
  · exact Submodule.span_mono (Submodule.subset_span (R := R))

section
variable {σ : Type} [Finite σ]

theorem le_weightedGaussNorm_of_mem {R : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hw : w.HasCenter R) {τ : K → MvPowerSeries σ K} (h0 : IsDeformationMap τ)
    (hk : MapsCoeffsInto τ (R : Set K)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {g : K} (hg : g ∈ R) :
    w.v g ≤ weightedGaussNorm w.v r (τ g) := by
  have hl := coeff_mul_pow_le_weightedGaussNorm (GaussNormMultiplicativity.isBoundedMulSeminorm_toFun_of_hasCenter hw) (hk g hg) hr0 hr1 0
  rwa [coeff_zero_eq_constantCoeff_apply, h0 g, map_zero, pow_zero, mul_one] at hl

theorem weightedGaussNorm_weightedGaussNorm_eq_max {R : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hw : w.HasCenter R) {τ : K → MvPowerSeries σ K} (h0 : IsDeformationMap τ)
    (hk : MapsCoeffsInto τ (R : Set K)) (ε : σ → Bool) (grp : ∀ f, composeExpansions τ τ f = subst (formalGroupLaw ε (1 : K)) (τ f))
    {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) {f : K} (hf : f ∈ R) :
    weightedGaussNorm (fun g => weightedGaussNorm w.v r (τ g)) r' (τ f) = weightedGaussNorm w.v (max r r') (τ f) := by
  have h := GaussNormMultiplicativity.isBoundedMulSeminorm_toFun_of_hasCenter hw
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
    have hs := coeff_subst_formalGroupLaw_mul_le_weightedGaussNorm w hw ε (hk f hf) hr0 hr1 hr0' hr1' d' d
    rw [← grp f, coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions] at hs
    rwa [mul_assoc]
  · apply weightedGaussNorm_le_of_forall_le
    intro e
    rcases le_total r r' with hrr | hrr
    · rw [max_eq_right hrr]
      calc w.v (coeff e (τ f)) * r' ^ e.degree ≤ weightedGaussNorm w.v r (τ (coeff e (τ f))) * r' ^ e.degree :=
            mul_le_mul_of_nonneg_right (le_weightedGaussNorm_of_mem hw h0 hk hr0 hr1 (hk f hf e)) (pow_nonneg hr0' _)
        _ ≤ _ := coeff_mul_pow_le_weightedGaussNorm_of_forall_le (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb e
    · rw [max_eq_left hrr]
      calc w.v (coeff e (τ f)) * r ^ e.degree ≤ weightedGaussNorm w.v r (τ f) := coeff_mul_pow_le_weightedGaussNorm h (hk f hf) hr0 hr1 e
        _ = weightedGaussNorm w.v r (τ (coeff 0 (τ f))) * r' ^ (0 : σ →₀ ℕ).degree := by
            rw [coeff_zero_eq_constantCoeff_apply, h0 f, map_zero, pow_zero, mul_one]
        _ ≤ _ := coeff_mul_pow_le_weightedGaussNorm_of_forall_le (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb 0

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
