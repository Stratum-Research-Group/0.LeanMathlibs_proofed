import Desingularization.SemistableReduction.SncBlowups.IdealNormPullback
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mul_eq_coe_span_mul (S : Subalgebra k K) (A B : Set K) :
    Desingularization.LogRegularModels.spanIn S {f | ∃ a ∈ A, ∃ b ∈ B, f = a * b} =
      ((Submodule.span S A * Submodule.span S B : Submodule S K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold Desingularization.LogRegularModels.spanIn
  congr 2
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem coe_span_spanIn (S : Subalgebra k K) (T : Set K) :
    ((Submodule.span S (Desingularization.LogRegularModels.spanIn S T) : Submodule S K) : Set K) = Desingularization.LogRegularModels.spanIn S T := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem exists_pullback_eq_spanIn_of_isPrincipalAt_mul (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hIi : Desingularization.LogRegularModels.IsCoherentIdeal X I) (hJi : Desingularization.LogRegularModels.IsCoherentIdeal X J) {S R₀ : Subalgebra k K} (hloc : BirationalAlgebra.IsLocalSubalgebra S) (hR₀ : R₀ ∈ X)
    (hd : Desingularization.LogRegularModels.Dominates S R₀) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback X (mulIdeal I J)) S) :
    (∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.pullback X I S = Desingularization.LogRegularModels.spanIn S {a}) ∧ (∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.pullback X J S = Desingularization.LogRegularModels.spanIn S {a}) := by
  obtain ⟨g, hg⟩ := hp
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f₁, hf₁, h₁⟩ := exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hIi hR₀
    obtain ⟨f₂, hf₂, h₂⟩ := exists_ne_zero_mem_of_isCoherentIdeal hI hV hX hJi hR₀
    have hm : f₁ * f₂ ∈ mulIdeal I J R₀ := Submodule.subset_span ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hmem := mem_pullback_of_dominates (X := X) hR₀ hd hm
    rw [hg] at hmem
    obtain ⟨r, -, hr⟩ := exists_eq_mul_of_mem_spanIn_singleton hmem
    simp at hr
    rcases hr with hr | hr
    · exact h₁ hr
    · exact h₂ hr
  rw [(hI.pull_ops hX hloc ⟨R₀, hR₀, hd⟩).1] at hg
  unfold mulIdeal at hg
  rw [spanIn_mul_eq_coe_span_mul] at hg
  have hg' : Submodule.span S (Desingularization.LogRegularModels.pullback X I S) * Submodule.span S (Desingularization.LogRegularModels.pullback X J S) = Submodule.span S {g} :=
    SetLike.coe_injective hg
  have hpI : ∀ L : Desingularization.LogRegularModels.IdealSheaf k K, ((Submodule.span S (Desingularization.LogRegularModels.pullback X L S) : Submodule S K) : Set K) = Desingularization.LogRegularModels.pullback X L S :=
    fun L => coe_span_spanIn S _
  constructor
  · obtain ⟨a, ha, h⟩ := hB.princ_factor hloc hg0 hg'
    exact ⟨a, ha, by rw [← hpI I, h]; rfl⟩
  · rw [mul_comm] at hg'
    obtain ⟨a, ha, h⟩ := hB.princ_factor hloc hg0 hg'
    exact ⟨a, ha, by rw [← hpI J, h]; rfl⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
