import Desingularization.LogResolution.AdditivePolynomials.BasisApproximation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution

theorem countableResiduePointsOfHull_of_ringHomUniqueAndDisplaced {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p)
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : CountableResiduePointsOfHull k p := by
  intro K P _ _ _ _ _ _ v η n n' j T0 _ _ _ hbig m T' F U ⟨hU⟩ hBall hCnt
  classical
  let E0 : BigIsometricExtension k P := ⟨P, hbig, AlgHom.id k P, fun _ => rfl⟩
  obtain ⟨S, hSc, hS⟩ := hCnt E0
  let w : (K →ₐ[k] E0.Q) → (Fin U.M → P) := fun Q' a => ∑ l, U.A a l * Q' (U.h l)
  refine ⟨w '' S, hSc.image w, fun y hy hnear => ?_⟩
  have hK : ∀ c ∈ T'.K', c ∈ U.AA := fun c hc => U.aff.2.2.1 (hU.K' ▸ hc)
  have hy' : IsGoodPoint T'.K' U.AA y := hU.K' ▸ hy
  obtain ⟨ρ, hρ1, ⟨c2, hc2, hρ2⟩, hρK⟩ := exists_ringEquiv_near_id_of_isGoodPoint T'.toUltrametricSetting hbig hUU hSmallEmbeddingExtends U.AA hK y hy'
  have hρiso : ∀ x, ‖ρ x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact norm_eq_of_norm_sub_lt (hρ1 x hx)
  have hρs : ∀ t : P, ‖ρ.symm t - t‖ ≤ ‖t‖ ∧ (t ≠ 0 → ‖ρ.symm t - t‖ < ‖t‖) := by
    intro t
    have e : ‖ρ.symm t - t‖ = ‖ρ (ρ.symm t) - ρ.symm t‖ := by
      rw [RingEquiv.apply_symm_apply, norm_sub_rev]
    have e2 : ‖ρ.symm t‖ = ‖t‖ := by
      have := hρiso (ρ.symm t); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
    by_cases ht : t = 0
    · subst ht; simp
    · have hs : ρ.symm t ≠ 0 := by simpa using ht
      have := hρ1 _ hs
      rw [e, ← e2]
      exact ⟨this.le, fun _ => this⟩
  let ψ : U.AA →+* P := (ρ.symm : P →+* P).comp y
  have hψK : ∀ c (hc : c ∈ T'.K'), ψ ⟨c, hK c hc⟩ = c := fun c hc => by
    change ρ.symm (y ⟨c, hK c hc⟩) = c
    rw [hρK c hc, RingEquiv.symm_apply_apply]
  obtain ⟨c1, hc1, hnear'⟩ := hnear
  have hψη : ∃ c : ℝ, c < 1 ∧ ∀ h, ‖ψ ⟨η h, U.hL h⟩ - η h‖ ≤ c * ‖η h‖ := by
    refine ⟨max c1 c2, max_lt hc1 hc2, fun h => ?_⟩
    change ‖ρ.symm (y ⟨η h, U.hL h⟩) - η h‖ ≤ _
    have e : ‖ρ.symm (y ⟨η h, U.hL h⟩) - η h‖ = ‖y ⟨η h, U.hL h⟩ - ρ (η h)‖ := by
      rw [← hρiso, map_sub, RingEquiv.apply_symm_apply]
    rw [e]
    have h1 : ‖y ⟨η h, U.hL h⟩ - η h‖ ≤ c1 * ‖η h‖ := hnear' h
    have h2 : ‖ρ (η h) - η h‖ ≤ c2 * ‖η h‖ := hρ2 _ (T'.L_le h)
    have e3 : y ⟨η h, U.hL h⟩ - ρ (η h) = (y ⟨η h, U.hL h⟩ - η h) - (ρ (η h) - η h) := by ring
    rw [e3]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hUx : ∀ a, U.x a = F.x (Fin.cast hU.M a) := by
    intro a
    rw [U.x_eq, F.x_eq]
    exact Fintype.sum_equiv (finCongr hU.M) _ _ fun l => by rw [hU.A, hU.h]; rfl
  have hx : ∀ b, F.x b ∈ U.AA := fun b => by
    have := (U.aff.1 (Fin.cast hU.M.symm b)).1
    rwa [hUx, Fin.cast_cast, Fin.cast_eq_self] at this
  have hψx : ∀ b, ‖ψ ⟨F.x b, hx b⟩‖ ≤ 1 := fun b => by
    change ‖ρ.symm (y ⟨F.x b, hx b⟩)‖ ≤ 1
    have := hρiso (ρ.symm (y ⟨F.x b, hx b⟩))
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this]
    exact (hy.1 _).trans (F.x_le b)
  have hψc : ∀ a : U.AA, ‖ψ a‖ ≤ ‖(a : P)‖ := fun a => by
    change ‖ρ.symm (y a)‖ ≤ _
    have := hρiso (ρ.symm (y a))
    rw [RingEquiv.apply_symm_apply] at this
    rw [← this]
    exact hy.1 a
  obtain ⟨Q', hQ'S, hQ'⟩ := exists_mem_norm_basis_sub_sum_lt_one T' F hBall E0 S hS U.AA hK U.hL ψ hψK hψη hx hψx hU.AA hψc
  refine ⟨w Q', ⟨Q', hQ'S, rfl⟩, fun a => ?_⟩
  set b := Fin.cast hU.M a with hb
  have hW : w Q' a = ∑ l, F.A b l * Q' (F.h l) := by
    exact Fintype.sum_equiv (finCongr hU.M) _ _ fun l => by rw [hU.A, hU.h]; rfl
  have hyx : y ⟨U.x a, (U.aff.1 a).1⟩ = y ⟨F.x b, hx b⟩ := congrArg y (Subtype.ext (hUx a))
  have hQb := hQ' b
  change ‖ψ ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l)‖ < 1 at hQb
  rw [hW, hyx]
  have e : y ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l) =
      -(ρ.symm (y ⟨F.x b, hx b⟩) - y ⟨F.x b, hx b⟩) + (ψ ⟨F.x b, hx b⟩ - ∑ l, F.A b l * Q' (F.h l)) := by
    change _ = -(ρ.symm (y ⟨F.x b, hx b⟩) - y ⟨F.x b, hx b⟩) + (ρ.symm (y ⟨F.x b, hx b⟩) - _)
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hQb)
  rw [norm_neg]
  have hyb : ‖y ⟨F.x b, hx b⟩‖ ≤ 1 := (hy.1 _).trans (F.x_le b)
  by_cases ht : y ⟨F.x b, hx b⟩ = 0
  · rw [ht, map_zero, sub_zero, norm_zero]; exact one_pos
  · exact ((hρs _).2 ht).trans_le hyb

end Desingularization.LogResolution.AnalyticFrames
