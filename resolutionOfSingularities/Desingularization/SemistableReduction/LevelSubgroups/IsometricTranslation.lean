import Desingularization.SemistableReduction.LevelSubgroups.IsometricExtension
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  {r : ℕ} {a : Fin r → P}

lemma norm_symm_apply (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) (z : P) : ‖g.symm z‖ = ‖z‖ := by
  rw [← hg, AlgEquiv.apply_symm_apply]

lemma norm_pointOfLift (hφ : IsRestrictedSeriesLift K' N CC D φ₀) {t : P} (ht : IsGaussPointOver k (N : Set P) t) (y : CC) :
    ‖pointOfLift hφ t ht.1.le y‖ = ‖(y : P)‖ := by
  refine le_antisymm (norm_pointOfLift_le hφ ht.1.le y) ?_
  have h := norm_coeff_le_norm_evalAt ht (isRestricted_of_isRestrictedSeriesLift hφ y)
    (fun j => IntermediateField.subset_adjoin k _ (((hφ.1 y).1).1 j).1) 0
  rwa [(hφ.1 y).2] at h

lemma isBoundedCloseToInclusion_comp_pointOfLift (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) {t s : P}
    (ht : ‖t‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hgx : ∀ y : CC, g y = pointOfLift hφ t ht y) :
    IsBoundedCloseToInclusion K' CC (((g : P →ₐ[k] P) : P →+* P).comp (pointOfLift hφ s hs)) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  refine ⟨fun y => ?_, max c 0, max_lt hc1 one_pos, fun y hy => ?_⟩
  · show ‖g (pointOfLift hφ s hs y)‖ ≤ _
    rw [hg]
    exact norm_pointOfLift_le hφ hs y
  · show ‖g (pointOfLift hφ s hs y) - y‖ ≤ _
    have e : g (pointOfLift hφ s hs y) - y = g (pointOfLift hφ s hs y - y) + (g y - y) := by
      rw [map_sub]; ring
    rw [e, hgx]
    exact norm_add_le_of_le (by rw [hg]; exact norm_pointOfLift_sub_le hφ hs hc y hy) (norm_pointOfLift_sub_le hφ ht hc y hy)

lemma exists_isometric_algEquiv_pointOfLift_add_close (hφ : IsRestrictedSeriesLift K' N CC D φ₀) (hga : IsLiftOfGaAction K' CC D) (haff : IsAffinoidPresentation K' CC a)
    (hCN : CC ≤ N.toSubring)
    (univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
      (∀ g, ‖x g‖ = ‖(g : P)‖) →
      (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
      ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z)
    (hkC : ∀ c : k, algebraMap k P c ∈ CC) (hfixk : ∀ c : k, φ₀ ⟨_, hkC c⟩ = PowerSeries.C (algebraMap k P c))
    {lam : P} (hlam0 : lam ≠ 0) (hlamC : lam ∈ CC) (hfixlam : φ₀ ⟨lam, hlamC⟩ = PowerSeries.C lam)
    {t t'' : P} (ht : IsGaussPointOver k (N : Set P) t) (ht'' : ‖t''‖ = 1) (ht2 : ‖t + t''‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ y : CC, g y = pointOfLift hφ t ht.1.le y) ∧
      ∃ (s : P) (hs : ‖s‖ ≤ 1), s = g.symm (lam * t'') / lam ∧
        ∃ ρ, ρ < 1 ∧ ∀ y : CC, ‖g (pointOfLift hφ s hs y) - pointOfLift hφ (t + t'') ht2 y‖ ≤ ρ * ‖(y : P)‖ := by
  have hxk : ∀ c : k, pointOfLift hφ t ht.1.le ⟨_, hkC c⟩ = algebraMap k P c := fun c => by
    rw [pointOfLift_apply, hfixk, evalAt_C]
  obtain ⟨g, hg, hgx⟩ := exists_isometric_algEquiv_extending hCN univ hkC (pointOfLift hφ t ht.1.le) (norm_pointOfLift hφ ht) hxk
  have hglam : g lam = lam := by
    have h := hgx ⟨lam, hlamC⟩
    rw [pointOfLift_apply, hfixlam, evalAt_C] at h
    exact h
  set s := g.symm (lam * t'') / lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, norm_symm_apply g hg, norm_mul, ht'', mul_one, div_self (norm_ne_zero_iff.2 hlam0)]
  have hgs : g s = t'' := by
    rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply, hglam, mul_div_cancel_left₀ _ hlam0]
  refine ⟨g, hg, hgx, s, hs, rfl, ?_⟩
  have h1 := isBoundedCloseToInclusion_comp_pointOfLift hφ g hg ht.1.le hs hgx
  have h2 := isBoundedCloseToInclusion_pointOfLift hφ ht2 (t := t + t'')
  have r1 := hasResidueFlowAt_add_comp_pointOfLift hφ hga ht.1.le ht''.le hs g hg hgx hgs
  have r2 := hasResidueFlowAt_pointOfLift hφ ht2 (t := t + t'')
  obtain ⟨ρ, hρ1, hρ⟩ := exists_norm_sub_le_of_isBoundedCloseToInclusion haff h1 h2 (norm_sub_lt_one_of_hasResidueFlowAt haff r1 r2)
  exact ⟨ρ, hρ1, fun y => hρ y⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
