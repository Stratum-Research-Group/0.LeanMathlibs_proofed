import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.RenameInl
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {σ υ : Type}

theorem isUnitMultiple_map_of_eq_renameInlMap [Finite σ] (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ g ∈ S, i g ∈ S')
    {τ : PowerSeriesHom k K' (σ ⊕ υ)} {q₀ : K → MvPowerSeries σ K} {f : K} (h : IsUnitMultiple (S : Set K) q₀ f)
    (hq : τ (i f) = renameInlMap i σ υ (q₀ f)) : IsUnitMultiple (S' : Set K') τ (i f) := by
  obtain ⟨u, hu, hu1, he⟩ := h
  refine ⟨renameInlMap i σ υ u, hasCoeffsIn_mapInl i hSA hS hu, by rw [constantCoeff_mapInl, hu1, map_one], ?_⟩
  rw [hq, he, map_mul, mapInl_C]

theorem exists_isTranslationBall_of_isPureTranscendentalBy [Fintype σ] [Fintype υ] (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (v : υ → K') (hV : IsPureTranscendentalBy i v) (q₀ : PowerSeriesHom k K σ) (x : σ → K)
    (ε : σ → Bool) (hb : IsTranslationBall k q₀ x ε) :
    ∃ q : PowerSeriesHom k K' (σ ⊕ υ), IsTranslationBall k q (Sum.elim (fun l => i (x l)) v) (Sum.elim ε fun _ => true) ∧
      (∀ f, q (i f) = renameInlMap i σ υ (q₀ f)) ∧ ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a)) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' := (renameInlMap i σ υ).comp q₀
  obtain ⟨q, hqm, hqi, hqv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => C (v a) * (1 + X (Sum.inr a))) hV.1 hV.2
    (fun f => by simp only [ψ, AlgHom.comp_apply]; rw [constantCoeff_mapInl, hb.1 f]) (fun a => by simp)
  refine ⟨q, ⟨hqm, BallPushProperties.generatesOverPthPowers_sumElim_of_isPureTranscendentalBy i v x hV hb.2.1, ?_, ?_, ?_⟩, fun f => hqi f, hqv⟩
  · have h2 := GaussExtensionBallInvariance.pDegree_add_card i v hV hb.2.2.1
    simpa [Fintype.card_sum] using h2
  · rintro (l | a)
    · simp only [Sum.elim_inl]
      rw [hqi]
      show renameInlMap i σ υ (q₀ (x l)) = _
      rw [hb.2.2.2.1 l]
      by_cases h : ε l = true <;> simp [h, map_mul, map_add, map_one, mapInl_C, mapInl_X]
    · simp only [Sum.elim_inr, if_true]
      rw [hqv]; simp
  · rintro (l | a) h
    · exact (map_ne_zero i).2 (hb.2.2.2.2 l h)
    · exact hV.1.ne_zero a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
