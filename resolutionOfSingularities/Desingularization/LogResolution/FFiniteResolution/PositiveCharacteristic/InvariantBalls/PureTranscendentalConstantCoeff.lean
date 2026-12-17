import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScaledConstantCoeffSection
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScalarLaurentMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K Kc KU : Type u} [Field k] [Field K] [Algebra k K] [Field Kc] [Algebra k Kc] [Field KU] [Algebra k KU]
  {ι υ : Type}

theorem algHom_ext_of_isPureTranscendentalBy (hB : PowerSeriesHomExtensionLaws k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalBy ic μ) (hVU : IsPureTranscendentalBy κ w) {L : Type u} [CommRing L] [Algebra (⊥ : Subfield k) L]
    (φ₁ φ₂ : KU →ₐ[(⊥ : Subfield k)] L)
    (h1 : ∀ f, φ₁ (κ (ic f)) = φ₂ (κ (ic f))) (h2 : ∀ b, φ₁ (κ (μ b)) = φ₂ (κ (μ b)))
    (h3 : ∀ a, φ₁ (w a) = φ₂ (w a)) : φ₁ = φ₂ := by
  have hκ' := hB.algHom_ext_of_range_algebraMap_subset (Set.range ic ∪ Set.range μ) (φ₁.comp (κ.restrictScalars (⊥ : Subfield k)))
    (φ₂.comp (κ.restrictScalars (⊥ : Subfield k))) hVc.2 (by
      rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
      · exact h1 f
      · exact h2 b)
  have hκ : ∀ x : Kc, φ₁ (κ x) = φ₂ (κ x) := fun x => AlgHom.congr_fun hκ' x
  exact hB.algHom_ext_of_range_algebraMap_subset (Set.range κ ∪ Set.range w) φ₁ φ₂ hVU.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact hκ f
    · exact h3 a)

noncomputable def constantCoeffAlgHom (L : Type u) [Field L] [Algebra k L] : MvPowerSeries Unit L →ₐ[k] L :=
  { (constantCoeff : MvPowerSeries Unit L →+* L) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply {L : Type u} [Field L] [Algebra k L] (F : MvPowerSeries Unit L) :
    constantCoeffAlgHom (k := k) L F = constantCoeff F := rfl

theorem isConstantCoeffSection_of_isPureTranscendentalBy (hB : PowerSeriesHomExtensionLaws k) (ic : K →ₐ[k] Kc) (μ : ι → Kc) (κ : Kc →ₐ[k] KU) (w : υ → KU)
    (hVc : IsPureTranscendentalBy ic μ) (hVU : IsPureTranscendentalBy κ w) (τ : PowerSeriesHom k KU Unit) (h1 : ∀ f, constantCoeff (τ (κ (ic f))) = κ (ic f))
    (h2 : ∀ b, constantCoeff (τ (κ (μ b))) = κ (μ b)) (h3 : ∀ a, constantCoeff (τ (w a)) = w a) : IsConstantCoeffSection τ := by
  have := algHom_ext_of_isPureTranscendentalBy hB ic μ κ w hVc hVU (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom ((constantCoeff : MvPowerSeries Unit KU →+* KU).comp τ.toRingHom))
    (AlgHom.id (⊥ : Subfield k) KU) h1 h2 h3
  exact fun f => AlgHom.congr_fun this f

theorem coeff_rescaleFamily_map_mul_eq {KB : Type u} [Field KB] [Algebra k KB] [Fintype ι] (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (κ : Kc →ₐ[k] KU) (jc : Kc →ₐ[k] KB) (jU : KU →ₐ[k] KB) (hj : ∀ f, jU (κ (ic f)) = jc (ic f))
    (αc : PowerSeriesHom k Kc Unit) (αU : PowerSeriesHom k KU Unit) (αB : PowerSeriesHom k KB Unit) (e : ι → ℤ) (u : KU) (hμ0 : ∀ b, μ b ≠ 0)
    (hhom : ∀ (f : K) (n : ι → ℤ) (a : Unit →₀ ℕ), ∃ g,
      coeff a (αc (ic f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a = ic g * ∏ b, μ b ^ n b)
    (hU1 : ∀ f d, coeff d (αU (κ f)) = κ (coeff d (αc f)))
    (hB1 : ∀ f d, coeff d (αB (jc f)) = jc (coeff d (αc f)))
    (g : K) (n : ι → ℤ) (d : Unit →₀ ℕ) :
    coeff d (rescaleFamily (fun _ => jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b))) αB
        (jc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b)) =
      jU (coeff d (rescaleFamily (fun _ => u) αU (κ (ic g * ∏ b, μ b ^ n b)))) * jc (∏ b, μ b ^ n b) := by
  obtain ⟨g', hg'⟩ := hhom g n d
  have hE : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hμ0 b)
  have e1 : jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jc (∏ b, μ b ^ e b) ^ Finsupp.degree d =
      jc (ic g') * jc (∏ b, μ b ^ n b) := by
    rw [← map_pow, ← map_mul, hg', map_mul]
  have e2 : jU (κ (coeff d (αc (ic g * ∏ b, μ b ^ n b)))) * jU (κ (∏ b, μ b ^ e b)) ^ Finsupp.degree d =
      jc (ic g') * jU (κ (∏ b, μ b ^ n b)) := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hg', map_mul, map_mul, hj]
  unfold rescaleFamily
  rw [coeff_rescale, coeff_rescale, prod_pow_eq_pow_degree, prod_pow_eq_pow_degree, hB1, hU1, map_mul (jU), map_pow]
  have hB0 : jU (κ (∏ b, μ b ^ e b)) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]; exact hE
  have hv : jU u * jc (∏ b, μ b ^ e b) / jU (κ (∏ b, μ b ^ e b)) * jU (κ (∏ b, μ b ^ e b)) =
      jU u * jc (∏ b, μ b ^ e b) := div_mul_cancel₀ _ hB0
  have hv' := congrArg (· ^ Finsupp.degree d) hv
  apply mul_right_cancel₀ (pow_ne_zero (Finsupp.degree d) hB0)
  linear_combination (jc (coeff d (αc (ic g * ∏ b, μ b ^ n b))) * jU (κ (∏ b, μ b ^ n b))) * hv' +
    (jU u ^ Finsupp.degree d * jU (κ (∏ b, μ b ^ n b))) * e1 -
    (jU u ^ Finsupp.degree d * jc (∏ b, μ b ^ n b)) * e2
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
