import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImagePointLocality
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field L'] [Algebra Λ L'] [FaithfulSMul Λ L']
  (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

theorem isUnitIn_neg {R : Subalgebra Λ L} {z : L} (h : IsUnitIn R z) : IsUnitIn R (-z) :=
  ⟨neg_mem h.1, neg_ne_zero.2 h.2.1, by rw [inv_neg]; exact neg_mem h.2.2⟩

def composite (O : Subalgebra Λ L') : Subalgebra Λ L := (O.comap ρ).map η.val

theorem mem_composite {O : Subalgebra Λ L'} {z : L} : z ∈ composite η ρ O ↔ ∃ x : η, ρ x ∈ O ∧ (x : L) = z := by
  simp [composite, Subalgebra.mem_map, Subalgebra.mem_comap]

theorem isUnitIn_composite (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} {x : η}
    (h : IsUnitIn O (ρ x)) : IsUnitIn (composite η ρ O) (x : L) := by
  have hxu : IsUnitIn η (x : L) := by
    by_contra hc; exact h.2.1 ((hker x).2 hc)
  let y : η := ⟨(x : L)⁻¹, hxu.2.2⟩
  have hxy : x * y = 1 := Subtype.ext (by simp [y, mul_inv_cancel₀ hxu.2.1])
  have hρ : ρ x * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  refine ⟨(mem_composite η ρ).2 ⟨x, h.1, rfl⟩, hxu.2.1, (mem_composite η ρ).2 ⟨y, ?_, rfl⟩⟩
  rw [eq_inv_of_mul_eq_one_right hρ]; exact h.2.2

theorem isLocalSubalgebra_composite_of_isValuationSubalgebra (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {O : Subalgebra Λ L'} (hO : IsValuationSubalgebra O) :
    IsLocalSubalgebra (composite η ρ O) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_composite η ρ).1 hz
  rcases Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isLocalSubalgebra_of_isValuationSubalgebra hO _ hx with h | h
  · exact Or.inl (isUnitIn_composite η ρ hker h)
  · right
    have := isUnitIn_composite η ρ hker (x := 1 - x) (by simpa using h)
    simpa using this
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_finite_subset_isUnitIn_of_isNoetherianRing {A : Subalgebra Λ K} {T : Set K} (hN : IsNoetherianRing A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f := by
  obtain ⟨T', hT', hfin, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_finite_subset_spanIn_eq hN hT
  refine ⟨T', hT', hfin, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  by_contra hcon
  push Not at hcon
  have hsub : ∀ x ∈ spanIn A T', ∃ a ∈ p, x = (a : K) := by
    intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ⟨⟨x, hT (hT' hx)⟩, ?_, rfl⟩
      by_contra h
      exact hcon x hx ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hp _).2 h)
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add x y _ _ a b =>
      obtain ⟨a, ha, rfl⟩ := a; obtain ⟨b, hb, rfl⟩ := b; exact ⟨a + b, add_mem ha hb, rfl⟩
    | smul r x _ a => obtain ⟨a, ha, rfl⟩ := a; exact ⟨r * a, p.mul_mem_left _ ha, rfl⟩
  have hfs : f ∈ spanIn A T' := by rw [he]; exact Submodule.subset_span hf
  obtain ⟨a, ha, rfl⟩ := hsub f hfs
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.not_isUnitIn_localizationAt_of_mem hp ha hu
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
