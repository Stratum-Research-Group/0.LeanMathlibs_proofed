import Desingularization.SemistableReduction.SncBlowups.UnitRadiusSncDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem exists_mem_of_forall₂_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := exists_mem_of_forall₂_right t x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem exists_mem_of_forall₂_left {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h'⟩ := exists_mem_of_forall₂_left t x hx
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) :
    Desingularization.LogRegularModels.Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isLocalSubalgebra_of_mem (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hA).1

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S R) {f : K} (hf : f ∈ R) (hu : Desingularization.LogRegularModels.IsUnitIn S f) : Desingularization.LogRegularModels.IsUnitIn R f := by
  by_contra hn
  have : f ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hf, hn⟩
  exact (h.2 this).2 hu

theorem pullback_apply_of_mem (hI : BirationalAlgebra.CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : Desingularization.LogRegularModels.pullback X J R = J R := hI.pull_self hX hJ hR

theorem spanIn_one_eq (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simpa [Subalgebra.smul_def] using a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem isPrincipalAt_oneIdeal (R : Subalgebra k K) : IsPrincipalAt BirationalAlgebra.oneIdeal R := ⟨1, (spanIn_one_eq R).symm⟩

theorem mem_of_mem_normalizedBlowup_oneIdeal (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (h1 : Desingularization.LogRegularModels.IsCoherentIdeal X BirationalAlgebra.oneIdeal) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup X BirationalAlgebra.oneIdeal) : R ∈ X := by
  have hW := (hN.var hX h1).1
  have hR' := hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR'
  have h0 : R₀ ∈ Desingularization.LogRegularModels.normalizedBlowup X BirationalAlgebra.oneIdeal := (hN.of_princ hX h1 hR₀).2 (isPrincipalAt_oneIdeal R₀)
  have := hV.dom_eq hW h0 hR (isLocalSubalgebra_of_mem hB hV hW hR) hd (dominates_refl R)
  exact this ▸ hR₀

end Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
