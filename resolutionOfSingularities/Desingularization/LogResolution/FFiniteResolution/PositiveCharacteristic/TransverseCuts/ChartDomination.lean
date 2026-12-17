import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SncWhereRadiusIsUnit
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace ChartsNearGaussPointWithSupport
variable {k : Type u} [Field k]

theorem exists_rel_of_mem_right_of_forall₂ {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := exists_rel_of_mem_right_of_forall₂ t x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem exists_rel_of_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h'⟩ := exists_rel_of_mem_left_of_forall₂ t x hx
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

section
variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isLocalSubalgebra_of_mem (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hA).1

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (h : Dominates S R) {f : K} (hf : f ∈ R) (hu : IsUnitIn S f) : IsUnitIn R f := by
  by_contra hn
  have hmem : f ∈ nonUnitsIn R := ⟨hf, hn⟩
  exact (h.2 hmem).2 hu

theorem pullback_eq_of_mem (hI : BirationalSubalgebras.IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : pullback X J R = J R := hI.pull_self hX hJ hR
end
end ChartsNearGaussPointWithSupport
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_one_eq (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simpa [Subalgebra.smul_def] using a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt BirationalSubalgebras.unitIdeal R := ⟨1, (spanIn_one_eq R).symm⟩

theorem mem_of_mem_normalizedBlowup_unitIdeal (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    (h1 : IsCoherentIdeal X BirationalSubalgebras.unitIdeal) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup X BirationalSubalgebras.unitIdeal) : R ∈ X := by
  have hW := (hN.var hX h1).1
  have hR' := hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR'
  have h0 : R₀ ∈ normalizedBlowup X BirationalSubalgebras.unitIdeal := (hN.of_princ hX h1 hR₀).2 (isPrincipalAt_unitIdeal R₀)
  have heq := hV.dom_eq hW h0 hR (isLocalSubalgebra_of_mem hB hV hW hR) hd (dominates_refl R)
  exact heq ▸ hR₀
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
