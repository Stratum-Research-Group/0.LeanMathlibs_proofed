import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.RenameInl
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {σ υ : Type}

theorem scalesByUnit_map_of_renameInlMap [Finite σ] (hSA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {S' : Subalgebra vk.integer K'} (hS : ∀ g ∈ S, i g ∈ S')
    {τ : PowerSeriesHom vk K' (σ ⊕ υ)} {q₀ : K → MvPowerSeries σ K} {f : K} (h : ScalesByUnit (S : Set K) q₀ f)
    (hq : τ (i f) = renameInlMap i σ υ (q₀ f)) : ScalesByUnit (S' : Set K') τ (i f) := by
  obtain ⟨u, hu, hu1, he⟩ := h
  refine ⟨renameInlMap i σ υ u, hasCoeffsIn_renameInlMap i hSA hS hu, by rw [constantCoeff_renameInlMap, hu1, map_one], ?_⟩
  rw [hq, he, map_mul, renameInlMap_C]

theorem exists_isTranslationBall_sum_extension [Fintype σ] [Fintype υ] (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (v : υ → K') (hV : IsPurelyTranscendentalBy i v) (q₀ : PowerSeriesHom vk K σ) (x : σ → K)
    (ε : σ → Bool) (hb : IsTranslationBall vk q₀ x ε) :
    ∃ q : PowerSeriesHom vk K' (σ ⊕ υ), IsTranslationBall vk q (Sum.elim (fun l => i (x l)) v) (Sum.elim ε fun _ => true) ∧
      (∀ f, q (i f) = renameInlMap i σ υ (q₀ f)) ∧ ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a)) := by
  let ψ : K →ₐ[k] MvPowerSeries (σ ⊕ υ) K' := (renameInlMap i σ υ).comp q₀
  obtain ⟨q, hqm, hqi, hqv⟩ := hPowerSeriesExtension.ext i v ψ (fun a => C (v a) * (1 + X (Sum.inr a))) hV.1 hV.2
    (fun f => by simp only [ψ, AlgHom.comp_apply]; rw [constantCoeff_renameInlMap, hb.1 f]) (fun a => by simp)
  refine ⟨q, ⟨hqm, BallGaussPointProperties.isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy i v x hV hb.2.1, ?_, ?_, ?_⟩, fun f => hqi f, hqv⟩
  · let e := Fintype.equivFin υ
    have hV' : IsPurelyTranscendentalBy i (v ∘ e.symm) := ⟨hV.1.comp _ e.symm.injective, by rw [e.symm.surjective.range_comp]; exact hV.2⟩
    rw [BallGaussPointProperties.trdeg_eq_add_of_isPurelyTranscendentalBy i _ hV', hb.2.2.1]
    simp [Fintype.card_sum]
  · rintro (l | a)
    · simp only [Sum.elim_inl]
      rw [hqi]
      show renameInlMap i σ υ (q₀ (x l)) = _
      rw [hb.2.2.2.1 l]
      by_cases h : ε l = true <;> simp [h, map_mul, map_add, map_one, renameInlMap_C, renameInlMap_X]
    · simp only [Sum.elim_inr, if_true]
      rw [hqv]; simp
  · rintro (l | a) h
    · exact (map_ne_zero i).2 (hb.2.2.2.2 l h)
    · exact hV.1.ne_zero a

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
