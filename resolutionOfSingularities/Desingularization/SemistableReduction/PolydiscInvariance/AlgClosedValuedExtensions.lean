import Desingularization.SemistableReduction.PolydiscInvariance.GaussValuationOnBoundedSeries
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤)
  (σ : Type) [Finite σ]

abbrev BoundedFractionField := FractionRing (boundedSeries hWeightedBoundProperties η hR σ)

theorem nonZeroDivisors_le_primeCompl_supp_gaussValuation : nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ) ≤ (gaussValuation hWeightedBoundProperties η hR (σ := σ)).supp.primeCompl := by
  intro x hx
  have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
  show x ∉ (gaussValuation hWeightedBoundProperties η hR).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hx0
  have h1 : Desingularization.SemistableReduction.BallPresentations.gaussNorm η (x : MvPowerSeries σ K) = 0 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
    simpa [gaussValuation_apply] using this
  exact Subtype.ext (eq_zero_of_gaussNorm_eq_zero hWeightedBoundProperties η hR x.2 h1)

noncomputable def gaussValuationFraction : Valuation (BoundedFractionField hWeightedBoundProperties η hR σ) ℝ≥0 :=
  (gaussValuation hWeightedBoundProperties η hR (σ := σ)).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_gaussValuation hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ)

theorem gaussValuationFraction_algebraMap (F : boundedSeries hWeightedBoundProperties η hR σ) :
    (gaussValuationFraction hWeightedBoundProperties η hR σ (algebraMap _ (BoundedFractionField hWeightedBoundProperties η hR σ) F) : ℝ) = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (F : MvPowerSeries σ K) := by
  rw [gaussValuationFraction, Valuation.extendToLocalization_apply_map_apply]; rfl

noncomputable def ofValuation {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (htriv : ∀ c : k, w (algebraMap k Ω c) ≤ 1) : Desingularization.LogRegularModels.SeminormPoint k Ω where
  R := ⊤
  v x := w x
  junk x hx := absurd (Algebra.mem_top) hx
  nonneg x := (w x).2
  one := by simp
  mul x _ y _ := by simp
  add x _ y _ := by exact_mod_cast w.map_add x y
  triv c := by exact_mod_cast htriv c
  supp x _ := by
    simp only [NNReal.coe_eq_zero, _root_.map_eq_zero, Desingularization.LogRegularModels.IsUnitIn, Algebra.mem_top, true_and, and_true, not_not]

structure AlgClosedValuedExtension where
  Ω : Type u
  instField : Field Ω
  cl : IsAlgClosed Ω
  instAlgebra : Algebra k Ω
  w : Desingularization.LogRegularModels.SeminormPoint k Ω
  top : w.R = ⊤
  ι : BoundedFractionField hWeightedBoundProperties η hR σ →ₐ[k] Ω
  val : ∀ x, w.v (ι x) = (gaussValuationFraction hWeightedBoundProperties η hR σ x : ℝ)

attribute [instance] AlgClosedValuedExtension.instField AlgClosedValuedExtension.cl AlgClosedValuedExtension.instAlgebra

theorem nonempty_algClosedValuedExtension (hnt : ∃ f : K, η.v f ≠ 0 ∧ η.v f ≠ 1) : Nonempty (AlgClosedValuedExtension hWeightedBoundProperties η hR σ) := by
  obtain ⟨f, hf0, hf1⟩ := hnt
  have hC : (C f : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
    ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 f (by simp [hR])⟩
  have hv : ∃ x, gaussValuationFraction hWeightedBoundProperties η hR σ x ≠ 0 ∧ gaussValuationFraction hWeightedBoundProperties η hR σ x ≠ 1 := by
    refine ⟨algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) ⟨_, hC⟩, ?_, ?_⟩
    · intro h; apply hf0
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
      simp only [gaussValuationFraction_algebraMap, NNReal.coe_zero] at this
      rwa [gaussNorm_C hWeightedBoundProperties η hR] at this
    · intro h; apply hf1
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
      simp only [gaussValuationFraction_algebraMap, NNReal.coe_one] at this
      rwa [gaussNorm_C hWeightedBoundProperties η hR] at this
  obtain ⟨Ω, _, _, w, ιr, hw⟩ := Desingularization.SemistableReduction.ImmediateExtensions.AlgClosedValuationExtension.exists_isAlgClosed_valuation_extension (gaussValuationFraction hWeightedBoundProperties η hR σ) hv
  letI alg : Algebra k Ω := (ιr.comp (algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ))).toAlgebra
  have htriv : ∀ c : k, w (algebraMap k Ω c) ≤ 1 := by
    intro c
    show w (ιr (algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ) c)) ≤ 1
    rw [hw, IsScalarTower.algebraMap_apply k (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ), ← NNReal.coe_le_coe, gaussValuationFraction_algebraMap]
    have : ((algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) =
        C (algebraMap k K c) := by
      rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]
    rw [this, gaussNorm_C hWeightedBoundProperties η hR]
    exact η.triv c
  exact ⟨⟨Ω, inferInstance, inferInstance, alg, ofValuation w htriv, rfl, AlgHom.mk ιr (fun c => rfl),
    fun x => by simp [ofValuation, hw]⟩⟩

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
