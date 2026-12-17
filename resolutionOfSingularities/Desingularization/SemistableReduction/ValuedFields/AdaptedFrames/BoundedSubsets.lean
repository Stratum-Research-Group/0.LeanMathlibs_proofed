import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiniteSupportSums
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

def BoundedSubset (g : P →+* P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → M), supNorm (∑ s, g (c s) • S.ex (h s)) = supNorm (∑ s, c s • S.ex (h s))

lemma symm_apply (g : P ≃+* P) (hg : S.BoundedSubset (g : P →+* P)) : S.BoundedSubset (g.symm : P →+* P) := by
  intro r c h
  have := hg r (fun s => g.symm (c s)) h
  simp only [RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
  exact this.symm

variable [CompleteSpace P]

theorem smul_point (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) (hg : S.BoundedSubset (g : P →+* P)) {z : Fin m → P}
    (hz : ∀ l, ‖z l‖ ≤ 1) :
    ∃ z' : Fin m → P, (∀ l, ‖z' l‖ ≤ 1) ∧ ∀ h, g (evalAt z (S.ex h)) = evalAt z' (S.ex h) := by
  obtain ⟨gz, -, hgz, -⟩ := S.trans z hz
  set Q : M →+* P := (g : P →+* P).comp ((gz : P →+* P).comp ((η : K →+* P).comp (M.val : M →+* K)))
  have hQ : ∀ h, Q h = g (evalAt z (S.ex h)) := fun h => by
    simp only [Q, RingHom.coe_comp, Function.comp_apply]; rw [← hgz h]; rfl
  obtain ⟨z', hz', hQz⟩ := S.exists_point Q fun r c h => by
    simp only [hQ]
    have e : ∑ s, c s * g (evalAt z (S.ex (h s))) = g (evalAt z (∑ s, g.symm (c s) • S.ex (h s))) := by
      rw [isLinearMap_eval _ _ (fun s => S.restr _) hz, map_sum]
      simp only [map_mul, RingEquiv.apply_symm_apply]
    rw [e, hgn]
    refine (norm_eval_le hz _ (S.hasBoundedCoeffs_linear _ _)).trans (le_of_eq ?_)
    exact S.symm_apply g hg r c h
  exact ⟨z', hz', fun h => (hQ h).symm.trans (hQz h)⟩

theorem point_unique {z z' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (h : ∀ g, evalAt z (S.ex g) = evalAt z' (S.ex g)) : z = z' := by
  funext l
  obtain ⟨r, p, hh, hX⟩ := S.exists_finite_representation _ (S.coord l)
  have e1 := eval_X z l
  have e2 := eval_X z' l
  rw [hX, isLinearMap_eval _ _ (fun s => S.restr _) hz] at e1
  rw [hX, isLinearMap_eval _ _ (fun s => S.restr _) hz'] at e2
  rw [← e1, ← e2]
  simp only [h]

theorem map_transport (g₀ : P ≃+* P) (hgn : ∀ x, ‖g₀ x‖ = ‖x‖) (hgK : ∀ x ∈ S.K', g₀ x = x)
    {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {z w w' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hw : ∀ l, ‖w l‖ ≤ 1) (hw' : ∀ l, ‖w' l‖ ≤ 1)
    (hgz : ∀ h : M, g₀ (η h) = evalAt z (S.ex h)) (hgw : ∀ h, g₀ (evalAt w' (S.ex h)) = evalAt w (S.ex h))
    (hmov : MovedSet η S.ex S.K' δ 0 w') : MovedSet η S.ex S.K' δ z w := by
  intro r c h hc hle
  have := hmov r c h hc hle
  simp only [S.exists_eval_eq_zero] at this
  rw [← hgn] at this
  convert this using 2
  rw [map_sub, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hgK _ (hc s), hgw]
  · exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hgK _ (S.base δ hδ _ (hc s)), hgz]

lemma map_mem_nhds (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) {Q Q' : M → P} (h : IsNear Q Q') :
    IsNear (fun x => g (Q x)) (fun x => g (Q' x)) := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨c, hc, fun x => by simp only; rw [← map_sub, hgn, hgn]; exact hd x⟩

theorem class_at_point (g₀ : P ≃+* P) (hgn : ∀ x, ‖g₀ x‖ = ‖x‖) (hgK : ∀ x ∈ S.K', g₀ x = x)
    (hgB : S.BoundedSubset (g₀ : P →+* P)) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgz : ∀ h : M, g₀ (η h) = evalAt z (S.ex h)) :
    (∀ δ ∈ S.Γ, ∃ w : Fin m → P, (∀ l, ‖w l‖ ≤ 1) ∧
      IsNear (fun h : M => evalAt z (S.ex h)) (fun h => evalAt w (S.ex h)) ∧ MovedSet η S.ex S.K' δ z w) ∧
    (∀ w : Fin m → P, (∀ l, ‖w l‖ ≤ 1) → IsNear (fun h : M => evalAt z (S.ex h)) (fun h => evalAt w (S.ex h)) →
      ∃ δ ∈ S.Γ, MovedSet η S.ex S.K' δ z w) := by
  constructor
  · intro δ hδ
    obtain ⟨w', hw', hnear, hmov⟩ := S.cls2 δ hδ
    obtain ⟨w, hw, hgw⟩ := S.smul_point g₀ hgn hgB hw'
    refine ⟨w, hw, ?_, S.map_transport g₀ hgn hgK hδ hz hw hw' hgz hgw hmov⟩
    have := map_mem_nhds g₀ hgn hnear
    simp only [hgz, hgw] at this
    exact this
  · intro w hw hnear
    obtain ⟨w₁, hw₁, hgw₁⟩ := S.smul_point g₀.symm (fun x => by rw [← hgn, RingEquiv.apply_symm_apply])
      (S.symm_apply g₀ hgB) hw
    have hnear₁ : IsNear (fun h : M => η h) (fun h => evalAt w₁ (S.ex h)) := by
      have := map_mem_nhds g₀.symm (fun x => by rw [← hgn, RingEquiv.apply_symm_apply]) hnear
      simp only [← hgz, hgw₁, RingEquiv.symm_apply_apply] at this
      exact this
    obtain ⟨δ, hδ, hmov⟩ := S.cls1 w₁ hw₁ hnear₁
    refine ⟨δ, hδ, S.map_transport g₀ hgn hgK hδ hz hw hw₁ hgz (fun h => ?_) hmov⟩
    rw [← hgw₁, RingEquiv.apply_symm_apply]

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
