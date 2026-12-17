import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.UnitDenominatorFractions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem mapsCoeffsInto_adjoin_image_union (hSA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) {σ υ : Type} [Finite σ] {R : Subalgebra vk.integer K} {q₀ : PowerSeriesHom vk K σ}
    (hq0 : MapsCoeffsInto q₀ (R : Set K)) {p : K} (hps : ScalesByUnit (R : Set K) q₀ p) (v : υ → K') (N : υ → ℕ)
    (hv0 : ∀ a, v a ≠ 0) (q : PowerSeriesHom vk K' (σ ⊕ υ)) (hqi : ∀ f, q (i f) = renameInlMap i σ υ (q₀ f))
    (hqv : ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a))) :
    MapsCoeffsInto q (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) : Set K') := by
  set B' := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))
  have hsub : (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) ⊆ B' := Algebra.subset_adjoin
  have hiR : ∀ g ∈ R, i g ∈ B' := fun g hg => hsub (Or.inl ⟨g, hg, rfl⟩)
  have h1X : ∀ a, HasCoeffsIn (B' : Set K') (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') :=
    fun a => BallGaussPointProperties.hasCoeffsIn_add (hasCoeffsIn_one B') (BallGaussPointProperties.hasCoeffsIn_X B' _)
  intro f hf
  refine hK.kadjoin q (B := B') ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [hqi]; exact hasCoeffsIn_renameInlMap i hSA hiR (hq0 g hg)
  · rw [hqv]; exact coefIn_mul (hasCoeffsIn_C (hsub (Or.inr (Or.inl ⟨a, rfl⟩)))) (h1X a)
  · dsimp only
    have hcc : constantCoeff (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') = 1 := by simp
    obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv (R := B') (h1X a) (by rw [hcc]; exact BallGaussPointProperties.isUnitIn_one B')
    obtain ⟨u, hu, -, he⟩ := scalesByUnit_map_of_renameInlMap i hSA hiR hps (hqi p)
    have hinvq : q ((v a)⁻¹) = C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹ := by
      have e1 : q ((v a)⁻¹) * q (v a) = 1 := by rw [← map_mul, inv_mul_cancel₀ (hv0 a), map_one]
      have e2 : q (v a) * (C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹) = 1 := by
        rw [hqv]
        calc C (v a) * (1 + X (Sum.inr a)) * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹)
            = C (v a * (v a)⁻¹) * ((1 + X (Sum.inr a)) * (1 + X (Sum.inr a))⁻¹) := by rw [map_mul]; ring
          _ = 1 := by rw [mul_inv_cancel₀ (hv0 a), map_one, hmul, one_mul]
      exact left_inv_eq_right_inv e1 e2
    rw [div_eq_mul_inv, map_mul, map_pow, he, hinvq]
    have e3 : (C (i p) * u) ^ N a * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹) =
        C (i p ^ N a / v a) * (u ^ N a * (1 + X (Sum.inr a))⁻¹) := by
      rw [div_eq_mul_inv, map_mul, map_pow, mul_pow]; ring
    rw [e3]
    exact coefIn_mul (hasCoeffsIn_C (hsub (Or.inr (Or.inr ⟨a, rfl⟩)))) (coefIn_mul (hasCoeffsIn_pow hu _) hinv)

theorem map_mem_radical {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (hRS : ∀ g ∈ R, i g ∈ S) {f m : K}
    (h : f ∈ radical R {m}) : i f ∈ radical S {i m} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_span_singleton.1 hn
  exact ⟨hRS f hf, n, mem_span_singleton.2 ⟨i a, hRS a ha, by rw [← map_pow, e, map_mul]⟩⟩

theorem mem_radical_singleton_trans {R : Subalgebra vk.integer K} {f m m' : K} (h : f ∈ radical R {m}) (hm : m ∈ span R {m'}) :
    f ∈ radical R {m'} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_span_singleton.1 hn
  obtain ⟨b, hb, e'⟩ := mem_span_singleton.1 hm
  exact ⟨hf, n, mem_span_singleton.2 ⟨a * b, R.mul_mem ha hb, by rw [e, e']; ring⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
