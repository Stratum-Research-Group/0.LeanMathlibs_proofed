import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IsometryExtension
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  {r : ℕ} {a : Fin r → P}

lemma isometry_symm (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) (z : P) : ‖g.symm z‖ = ‖z‖ := by
  rw [← hg, AlgEquiv.apply_symm_apply]

lemma isometry_substitution (hφ : IsLift K' N CC D φ₀) {t : P} (ht : gaussNormOver k (N : Set P) t) (y : CC) :
    ‖generatorX hφ t ht.1.le y‖ = ‖(y : P)‖ := by
  refine le_antisymm (norm_extension_le hφ ht.1.le y) ?_
  have := coeff_le_eval ht (restrict_of_lift hφ y)
    (fun j => IntermediateField.subset_adjoin k _ (((hφ.1 y).1).1 j).1) 0
  rwa [(hφ.1 y).2] at this

lemma isCohomologicallyFlat_comp (hφ : IsLift K' N CC D φ₀) (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) {t s : P}
    (ht : ‖t‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hgx : ∀ y : CC, g y = generatorX hφ t ht y) :
    IsGoodReduction K' CC (((g : P →ₐ[k] P) : P →+* P).comp (generatorX hφ s hs)) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  refine ⟨fun y => ?_, max c 0, max_lt hc1 one_pos, fun y hy => ?_⟩
  · show ‖g (generatorX hφ s hs y)‖ ≤ _
    rw [hg]; exact norm_extension_le hφ hs y
  · show ‖g (generatorX hφ s hs y) - y‖ ≤ _
    have e : g (generatorX hφ s hs y) - y = g (generatorX hφ s hs y - y) + (g y - y) := by rw [map_sub]; ring
    rw [e, hgx]
    exact norm_add_le_max (by rw [hg]; exact norm_extension_lt_margin hφ hs hc y hy) (norm_extension_lt_margin hφ ht hc y hy)

lemma group_closed (hφ : IsLift K' N CC D φ₀) (hga : IsGaussValuation K' CC D) (haff : AffineChart K' CC a)
    (hCN : CC ≤ N.toSubring)
    (univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
      (∀ g, ‖x g‖ = ‖(g : P)‖) →
      (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
      ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z)
    (hkC : ∀ c : k, algebraMap k P c ∈ CC) (hfixk : ∀ c : k, φ₀ ⟨_, hkC c⟩ = PowerSeries.C (algebraMap k P c))
    {lam : P} (hlam0 : lam ≠ 0) (hlamC : lam ∈ CC) (hfixlam : φ₀ ⟨lam, hlamC⟩ = PowerSeries.C lam)
    {t t'' : P} (ht : gaussNormOver k (N : Set P) t) (ht'' : ‖t''‖ = 1) (ht2 : ‖t + t''‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ y : CC, g y = generatorX hφ t ht.1.le y) ∧
      ∃ (s : P) (hs : ‖s‖ ≤ 1), s = g.symm (lam * t'') / lam ∧
        ∃ ρ, ρ < 1 ∧ ∀ y : CC, ‖g (generatorX hφ s hs y) - generatorX hφ (t + t'') ht2 y‖ ≤ ρ * ‖(y : P)‖ := by
  have hxk : ∀ c : k, generatorX hφ t ht.1.le ⟨_, hkC c⟩ = algebraMap k P c := fun c => by
    rw [extension_apply, hfixk, eval_C]
  obtain ⟨g, hg, hgx⟩ := isometry_extend hCN univ hkC (generatorX hφ t ht.1.le) (isometry_substitution hφ ht) hxk
  have hglam : g lam = lam := by
    have := hgx ⟨lam, hlamC⟩
    rw [extension_apply, hfixlam, eval_C] at this; exact this
  set s := g.symm (lam * t'') / lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, isometry_symm g hg, norm_mul, ht'', mul_one, div_self (norm_ne_zero_iff.2 hlam0)]
  have hgs : g s = t'' := by
    rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply, hglam, mul_div_cancel_left₀ _ hlam0]
  refine ⟨g, hg, hgx, s, hs, rfl, ?_⟩
  have h1 := isCohomologicallyFlat_comp hφ g hg ht.1.le hs hgx
  have h2 := extension_good hφ ht2 (t := t + t'')
  have r1 := group_residueAt hφ hga ht.1.le ht''.le hs g hg hgx hgs
  have r2 := residueAt_extension hφ ht2 (t := t + t'')
  obtain ⟨ρ, hρ1, hρ⟩ := good_two haff h1 h2 (residueAt_eq_of_near haff r1 r2)
  exact ⟨ρ, hρ1, fun y => hρ y⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GaussNormEstimates
