import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤)
  (σ : Type) [Finite σ]

def baseConstRingHom : k →+* boundedSeries hWeightedBoundProperties η hR σ :=
  ((C (σ := σ) (R := K)).comp (algebraMap k K)).codRestrict (boundedSeries hWeightedBoundProperties η hR σ) fun c =>
    ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 _ (by simp [hR])⟩

instance instAlgebraBoundedSeries : Algebra k (boundedSeries hWeightedBoundProperties η hR σ) := (baseConstRingHom hWeightedBoundProperties η hR σ).toAlgebra

theorem coe_algebraMap_boundedSeries (c : k) : ((algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) =
    C (algebraMap k K c) := rfl

abbrev BoundedFractionField := FractionRing (boundedSeries hWeightedBoundProperties η hR σ)

theorem nonZeroDivisors_le_gaussValuation_supp_primeCompl : nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ) ≤ (gaussValuation hWeightedBoundProperties η hR (σ := σ)).supp.primeCompl := by
  intro x hx
  have hx0 : x ≠ 0 := nonZeroDivisors.ne_zero hx
  show x ∉ (gaussValuation hWeightedBoundProperties η hR).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hx0
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (x : MvPowerSeries σ K) = 0 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
    simpa [gaussValuation_apply] using this
  exact Subtype.ext (eq_zero_of_gaussNorm_eq_zero hWeightedBoundProperties η hR x.2 h1)

noncomputable def gaussValuationFraction : Valuation (BoundedFractionField hWeightedBoundProperties η hR σ) ℝ≥0 :=
  (gaussValuation hWeightedBoundProperties η hR (σ := σ)).extendToLocalization (nonZeroDivisors_le_gaussValuation_supp_primeCompl hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ)

theorem gaussValuationFraction_algebraMap (F : boundedSeries hWeightedBoundProperties η hR σ) :
    (gaussValuationFraction hWeightedBoundProperties η hR σ (algebraMap _ (BoundedFractionField hWeightedBoundProperties η hR σ) F) : ℝ) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K) := by
  rw [gaussValuationFraction, Valuation.extendToLocalization_apply_map_apply]; rfl

noncomputable def ofValuation {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (htriv : (∀ c : k, w (algebraMap k Ω c) = vk c) ∨ ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : SeminormPoint vk Ω where
  R := ⊤
  v x := w x
  junk x hx := absurd (Algebra.mem_top) hx
  nonneg x := (w x).2
  one := by simp
  mul x _ y _ := by simp
  add x _ y _ := by exact_mod_cast w.map_add x y
  triv := by exact_mod_cast htriv
  supp x _ := by
    simp only [NNReal.coe_eq_zero, _root_.map_eq_zero, IsUnitIn, Algebra.mem_top, true_and, and_true, not_not]

structure AlgClosedValuedExtension where
  Ω : Type u
  instField : Field Ω
  cl : IsAlgClosed Ω
  instAlgebra : Algebra k Ω
  w : SeminormPoint vk Ω
  top : w.R = ⊤
  ι : BoundedFractionField hWeightedBoundProperties η hR σ →ₐ[k] Ω
  val : ∀ x, w.v (ι x) = (gaussValuationFraction hWeightedBoundProperties η hR σ x : ℝ)

attribute [instance] AlgClosedValuedExtension.instField AlgClosedValuedExtension.cl AlgClosedValuedExtension.instAlgebra

theorem nonempty_algClosedValuedExtension_of_exists_ne (hnt : ∃ f : K, η.v f ≠ 0 ∧ η.v f ≠ 1) : Nonempty (AlgClosedValuedExtension hWeightedBoundProperties η hR σ) := by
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
  obtain ⟨Ω, _, _, w, ιr, hw⟩ := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.SpectralValuation.exists_isAlgClosed_valuation_extension (gaussValuationFraction hWeightedBoundProperties η hR σ) hv
  letI alg : Algebra k Ω := (ιr.comp (algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ))).toAlgebra
  have hval : ∀ c : k, (w (algebraMap k Ω c) : ℝ) = η.v (algebraMap k K c) := by
    intro c
    show (w (ιr (algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ) c)) : ℝ) = _
    rw [hw, IsScalarTower.algebraMap_apply k (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ), gaussValuationFraction_algebraMap, coe_algebraMap_boundedSeries,
      gaussNorm_C hWeightedBoundProperties η hR]
  have htriv : (∀ c : k, w (algebraMap k Ω c) = vk c) ∨ ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := by
    rcases η.triv with h | h
    · exact Or.inl fun c => NNReal.coe_injective ((hval c).trans (h c))
    · exact Or.inr fun c hc => NNReal.coe_injective ((hval c).trans (h c hc))
  exact ⟨⟨Ω, inferInstance, inferInstance, alg, ofValuation w htriv, rfl, AlgHom.mk ιr (fun c => rfl),
    fun x => by simp [ofValuation, hw]⟩⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
