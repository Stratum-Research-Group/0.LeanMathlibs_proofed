import Desingularization.SemistableReduction.SeriesFamilies.BallTranslationSubst
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ne_zero_of_isPureTranscendentalBasis (i : K →ₐ[k] K') (T : K') (hv : IsPureTranscendentalBasis i ![T]) : T ≠ 0 := by
  simpa using hv.1.ne_zero 0

theorem map_ne_zero_of_isLogCoordSystem (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ] (x : σ → K)
    (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ) (hL : IsLogCoordSystem π y x ε τ₀) (a : σ) (hε : ε a = true) : i (x a) ≠ 0 := by
  have hmem := hL.mem a
  rw [if_pos hε] at hmem
  obtain ⟨m, hm, m', hm', hxm⟩ := hmem
  intro h
  apply div_ne_zero hm.2.1 hm'.2.1
  rw [← hxm]
  exact (map_eq_zero i).1 h

theorem subst_eq_X_of_expand_eq_subst (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hv : IsPureTranscendentalBasis i ![T])
    (hL : IsLogCoordSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) (G : Fin p.N → MvPowerSeries (Fin p.N) K')
    (hG0 : ∀ a, constantCoeff (G a) = 0) (hG : ∀ f, p.τ f = subst G (p.τ f)) (a : Fin p.N) : G a = X a := by
  have ha : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hT : (C T : MvPowerSeries (Fin p.N) K') ≠ 0 := fun h => ne_zero_of_isPureTranscendentalBasis i T hv (by
    simpa using congrArg constantCoeff h)
  have h := hG (i (x (e a)))
  rw [hb.2 a] at h
  split_ifs at h with hε
  · have hc : (C (i (x (e a))) : MvPowerSeries (Fin p.N) K') ≠ 0 := fun h' =>
      map_ne_zero_of_isLogCoordSystem i π y x ε τ₀ hL (e a) hε (by simpa using congrArg constantCoeff h')
    rw [subst_mul ha, subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha,
      ← map_one (C (σ := Fin p.N) (R := K')), subst_C] at h
    have h2 := mul_left_cancel₀ hc h
    rw [map_one] at h2
    exact (mul_left_cancel₀ hT (add_left_cancel h2)).symm
  · rw [subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha] at h
    exact (mul_left_cancel₀ hT (add_left_cancel h)).symm

end Desingularization.SemistableReduction.BallFamilies.BallPresentations
