import Desingularization.SemistableReduction.SncBlowups.PrincipalPullbackOfProduct
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem pullback_pow_subset_of_idealNorm_lt (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k) {X W₂ : Desingularization.LogRegularModels.Model k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hW₂ : Desingularization.LogRegularModels.IsNormalVariety W₂) (hover : BirationalAlgebra.LiesOver W₂ X) {b π : Desingularization.LogRegularModels.IdealSheaf k K} (hb : Desingularization.LogRegularModels.IsCoherentIdeal X b)
    (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π) {M : ℕ} (hpr : ∀ R ∈ W₂, ∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.pullback X (addIdeal b (powIdeal π M)) R = Desingularization.LogRegularModels.spanIn R {a})
    {u : Desingularization.LogRegularModels.SeminormPoint k K} {R₂ : Subalgebra k K} (hR₂ : R₂ ∈ W₂) (hc : u.HasCenter R₂)
    (hu : Desingularization.LogRegularModels.idealNorm X (powIdeal π M) u < Desingularization.LogRegularModels.idealNorm X (addIdeal b (powIdeal π M)) u) : Desingularization.LogRegularModels.pullback X (powIdeal π M) R₂ ⊆ Desingularization.LogRegularModels.pullback X b R₂ := by
  obtain ⟨R₀, hR₀, hd⟩ := hover R₂ hR₂
  have hloc := isLocalSubalgebra_of_mem hB hV hW₂ hR₂
  have hPM : Desingularization.LogRegularModels.IsCoherentIdeal X (powIdeal π M) := (hI.ops hπ hπ).2.2.1 M
  have hbM : Desingularization.LogRegularModels.IsCoherentIdeal X (addIdeal b (powIdeal π M)) := (hI.ops hb hPM).2.1
  obtain ⟨a, ha, hpa⟩ := hpr R₂ hR₂
  have e1 : Desingularization.LogRegularModels.pullback X (addIdeal b (powIdeal π M)) R₂ = Desingularization.LogRegularModels.spanIn R₂ (b R₀ ∪ powIdeal π M R₀) := by
    rw [hI.pull_at hX hR₀ hloc hd]
    unfold addIdeal
    rw [spanIn_spanIn_of_le hd.1]
  obtain ⟨t, htT, -, hspan⟩ := hB.gen_of_princ hloc ha (e1.symm.trans hpa)
  have hPsub : powIdeal π M R₀ ⊆ R₀ := apply_subset_of_isCoherentIdeal hI hV hX hPM hR₀
  rcases htT with htb | htP
  · intro f hf
    have : f ∈ Desingularization.LogRegularModels.pullback X (addIdeal b (powIdeal π M)) R₂ :=
      pullback_mono (fun R x hx => Submodule.subset_span (Or.inr hx)) R₂ hf
    rw [e1, hspan] at this
    exact spanIn_singleton_subset (mem_pullback_of_dominates hR₀ hd htb) this
  · exfalso
    have hc0 := hasCenter_of_dominates hc hd
    have h1 : u.v t ≤ Desingularization.LogRegularModels.idealNorm X (powIdeal π M) u := le_idealNorm hR₀ hc0 (fun R hR => apply_subset_of_isCoherentIdeal hI hV hX hPM hR) htP
    have h2 : Desingularization.LogRegularModels.idealNorm X (addIdeal b (powIdeal π M)) u ≤ u.v t := by
      rw [← hP.norm_pull hX hW₂ hover hbM ⟨R₂, hR₂, hc⟩]
      apply idealNorm_le (u.nonneg t)
      intro R hR hcR f hf
      have hRR : R = R₂ := hP.cen_uniq hW₂ hR hR₂ hcR hc
      rw [hRR, e1, hspan] at hf
      obtain ⟨r, hr, rfl⟩ := exists_eq_mul_of_mem_spanIn_singleton hf
      rw [u.mul r (hc.1 hr) t (hc.1 (hd.1 (hPsub htP)))]
      exact mul_le_of_le_one_left (u.nonneg t) (hc.2 r hr).1
    linarith

theorem self_subset_of_one_mem (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ J R) : (R : Set K) ⊆ J R := by
  intro x hx
  have hsp := (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).2.1
  rw [← hsp]
  have : x = (⟨x, hx⟩ : R) • (1 : K) := by simp [Subalgebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem exp_neg_one_pow (M : ℕ) : Real.exp (-1) ^ M = Real.exp (-(M : ℝ)) := by
  rw [← Real.exp_nat_mul]; ring_nf
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
