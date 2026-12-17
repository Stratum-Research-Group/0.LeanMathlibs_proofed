import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.PrincipalPullbackOfProduct
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem pullback_idealPow_subset_of_idealNorm_lt (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hP : CommutativeAlgebra.ValuationPointProperties vk) {X W₂ : ModelSpace vk K}
    (hX : IsSeparatedVariety X) (hW₂ : IsSeparatedVariety W₂) (hover : CommutativeAlgebra.IsOver W₂ X) {b π : IdealSheaf vk K} (hb : IsCoherentIdealSheaf X b)
    (hπ : IsCoherentIdealSheaf X π) {M : ℕ} (hpr : ∀ R ∈ W₂, ∃ a, a ≠ 0 ∧ pullback X (idealAdd b (idealPow π M)) R = span R {a})
    {u : SeminormPoint vk K} {R₂ : Subalgebra vk.integer K} (hR₂ : R₂ ∈ W₂) (hc : u.HasCenter R₂)
    (hu : idealNorm X (idealPow π M) u < idealNorm X (idealAdd b (idealPow π M)) u) : pullback X (idealPow π M) R₂ ⊆ pullback X b R₂ := by
  obtain ⟨R₀, hR₀, hd⟩ := hover R₂ hR₂
  have hloc := isLocalSubalgebra_of_mem hB hV hW₂ hR₂
  have hPM : IsCoherentIdealSheaf X (idealPow π M) := (hI.ops hπ hπ).2.2.1 M
  have hbM : IsCoherentIdealSheaf X (idealAdd b (idealPow π M)) := (hI.ops hb hPM).2.1
  obtain ⟨a, ha, hpa⟩ := hpr R₂ hR₂
  have e1 : pullback X (idealAdd b (idealPow π M)) R₂ = span R₂ (b R₀ ∪ idealPow π M R₀) := by
    rw [hI.pull_at hX hR₀ hloc hd]
    unfold idealAdd
    rw [span_span_of_le hd.1]
  obtain ⟨t, htT, -, hspan⟩ := hB.gen_of_princ hloc ha (e1.symm.trans hpa)
  have hPsub : idealPow π M R₀ ⊆ R₀ := idealSheaf_subset hI hV hX hPM hR₀
  rcases htT with htb | htP
  · intro f hf
    have hf' : f ∈ pullback X (idealAdd b (idealPow π M)) R₂ :=
      pullback_mono (fun R x hx => Submodule.subset_span (Or.inr hx)) R₂ hf
    rw [e1, hspan] at hf'
    exact span_singleton_subset_of_mem (mem_pullback_of_dominates hR₀ hd htb) hf'
  · exfalso
    have hc0 := hasCenter_of_dominates hc hd
    have h1 : u.v t ≤ idealNorm X (idealPow π M) u := le_idealNorm hR₀ hc0 (fun R hR => idealSheaf_subset hI hV hX hPM hR) htP
    have h2 : idealNorm X (idealAdd b (idealPow π M)) u ≤ u.v t := by
      rw [← hP.norm_pull hX hW₂ hover hbM ⟨R₂, hR₂, hc⟩]
      apply idealNorm_le (u.nonneg t)
      intro R hR hcR f hf
      have hRR : R = R₂ := hP.cen_uniq hW₂ hR hR₂ hcR hc
      rw [hRR, e1, hspan] at hf
      obtain ⟨r, hr, rfl⟩ := exists_eq_mul_of_mem_span_singleton hf
      rw [u.mul r (hc.1 hr) t (hc.1 (hd.1 (hPsub htP)))]
      exact mul_le_of_le_one_left (u.nonneg t) (hc.2 r hr).1
    linarith

theorem subset_idealSheaf_of_one_mem (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K}
    (hJ : IsCoherentIdealSheaf X J) {R : Subalgebra vk.integer K} (hR : R ∈ X) (h1 : (1 : K) ∈ J R) : (R : Set K) ⊆ J R := by
  intro x hx
  have hsp := (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).2.1
  rw [← hsp]
  have hx1 : x = (⟨x, hx⟩ : R) • (1 : K) := by simp [Subalgebra.smul_def]
  rw [hx1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem exp_neg_one_pow (M : ℕ) : Real.exp (-1) ^ M = Real.exp (-(M : ℝ)) := by
  rw [← Real.exp_nat_mul]; ring_nf
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
