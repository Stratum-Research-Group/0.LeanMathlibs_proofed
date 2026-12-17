import Desingularization.SemistableReduction.PolydiscInvariance.DeformationMultiplyingList
import Desingularization.SemistableReduction.PolydiscInvariance.DirectionHomogeneousWeights
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K Kc KU : Type u} [Field k] [Field K] [Algebra k K] [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU]
  {ι υ : Type}

theorem algHom_ext_of_eq_on_generators (hB : DeformationExtensionProperties k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalExtension ic μ) (hVU : IsPureTranscendentalExtension κ w) {L : Type u} [CommRing L] [IsDomain L] [Algebra k L] (φ₁ φ₂ : KU →ₐ[k] L)
    (h1 : ∀ f, φ₁ (κ (ic f)) = φ₂ (κ (ic f))) (h2 : ∀ b, φ₁ (κ (μ b)) = φ₂ (κ (μ b)))
    (h3 : ∀ a, φ₁ (w a) = φ₂ (w a)) : φ₁ = φ₂ := by
  have hκ : φ₁.comp κ = φ₂.comp κ := hB.hom_ext _ _ _ hVc.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b)
  exact hB.hom_ext _ _ _ hVU.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact AlgHom.congr_fun hκ f
    · exact h3 a)

noncomputable def constantCoeffAlgHom (L : Type u) [Field L] [Algebra k L] : MvPowerSeries Unit L →ₐ[k] L :=
  { (constantCoeff : MvPowerSeries Unit L →+* L) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply {L : Type u} [Field L] [Algebra k L] (F : MvPowerSeries Unit L) :
    constantCoeffAlgHom (k := k) L F = constantCoeff F := rfl

theorem isDeformation_of_constantCoeff_eq_on_generators (hB : DeformationExtensionProperties k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalExtension ic μ) (hVU : IsPureTranscendentalExtension κ w) (τ : SeriesAlgHom k KU Unit) (h1 : ∀ f, constantCoeff (τ (κ (ic f))) = κ (ic f))
    (h2 : ∀ b, constantCoeff (τ (κ (μ b))) = κ (μ b)) (h3 : ∀ a, constantCoeff (τ (w a)) = w a) : IsDeformation τ := by
  have := algHom_ext_of_eq_on_generators hB ic μ κ w hVc hVU ((constantCoeffAlgHom KU).comp τ) (AlgHom.id k KU) h1 h2 h3
  exact fun f => AlgHom.congr_fun this f

theorem coeff_rescaleSeries_mul_eq_of_homogeneous {KB : Type u} [Field KB] [Algebra k KB] [Fintype ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (κ : Kc →ₐ[k] KU) (jc : Kc →ₐ[k] KB) (jU : KU →ₐ[k] KB) (hj : ∀ f, jU (κ (ic f)) = jc (ic f))
    (αc : SeriesAlgHom k Kc Unit) (αU : SeriesAlgHom k KU Unit) (αB : SeriesAlgHom k KB Unit) (e : ι → ℤ) (u : KU) (hμ0 : ∀ b, μ b ≠ 0)
    (hhom : ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
      coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b)
    (hU1 : ∀ f d, coeff d (αU (κ f)) = κ (coeff d (αc f)))
    (hB1 : ∀ f d, coeff d (αB (jc f)) = jc (coeff d (αc f)))
    (g : K) (n : ι → ℤ) (d : Unit →₀ ℕ) :
    coeff d (rescaleSeries (fun _ => jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b))) αB
        (jc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b)) =
      jU (coeff d (rescaleSeries (fun _ => u) αU (κ (ic g * ∏ b, μ b ^ n b)))) * jc (∏ b, μ b ^ n b) := by
  obtain ⟨g', hg'⟩ := hhom g n d
  have hE : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hμ0 b)
  have e1 : jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jc (∏ b, μ b ^ e b) ^ Finsupp.degree d =
      jc (ic g') * jc (∏ b, μ b ^ n b) := by
    rw [← map_pow, ← map_mul, hg', map_mul]
  have e2 : jU (κ (coeff d (αc (ic g * ∏ b, μ b ^ n b)))) * jU (κ (∏ b, μ b ^ e b)) ^ Finsupp.degree d =
      jc (ic g') * jU (κ (∏ b, μ b ^ n b)) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hg', map_mul, map_mul, hj]
  unfold rescaleSeries
  rw [coeff_rescale, coeff_rescale, finsupp_prod_pow_eq_pow_degree, finsupp_prod_pow_eq_pow_degree, hB1, hU1, map_mul (jU), map_pow]
  have hB0 : jU (κ (∏ b, μ b ^ e b)) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]; exact hE
  have hv : jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b)) * jU (κ (∏ b, μ b ^ e b)) =
      jU u * jc (∏ b, μ b ^ e b) := div_mul_cancel₀ _ hB0
  have hv' := congrArg (· ^ Finsupp.degree d) hv
  apply mul_right_cancel₀ (pow_ne_zero (Finsupp.degree d) hB0)
  linear_combination (jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b))) * hv' +
    (jU u ^ Finsupp.degree d * jU (κ (∏ b, μ b ^ n b))) * e1 -
    (jU u ^ Finsupp.degree d * jc (∏ b, μ b ^ n b)) * e2
end Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
