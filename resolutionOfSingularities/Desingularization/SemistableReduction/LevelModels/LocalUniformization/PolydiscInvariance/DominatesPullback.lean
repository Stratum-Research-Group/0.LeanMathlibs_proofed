import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SpanRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_comap_iff {S : Subalgebra vk.integer K'} {f : K} : IsUnitIn (S.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn S (i f) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero]

theorem isLocalSubalgebra_comap {S : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra S) : CommutativeAlgebra.IsLocalSubalgebra (S.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h _ hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i).2 a)
  · exact Or.inr ((isUnitIn_comap_iff i).2 (by simpa using a))

theorem dominates_comap_of_dominates_map {S : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates S (R.map (i.restrictScalars vk.integer))) : Dominates (S.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x ⟨hx, hn⟩ => ⟨h.1 ⟨x, hx, rfl⟩, fun hu => ?_⟩⟩
  have hm : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨⟨x, hx, rfl⟩, fun hu' => hn ⟨hx, ?_, ?_⟩⟩
    · exact fun e => hu'.2.1 (by simp [e])
    · obtain ⟨y, hy, e⟩ := hu'.2.2
      rw [← map_inv₀] at e
      rwa [← i.injective e]
  exact (h.2 hm).2 ((isUnitIn_comap_iff i).1 hu)

theorem dominates_map {S : Subalgebra vk.integer K} {R : Subalgebra vk.integer K} (h : Dominates S R) : Dominates (S.map (i.restrictScalars vk.integer)) (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, fun x ⟨⟨y, hy, e⟩, hn⟩ => ?_⟩
  subst e
  refine ⟨⟨y, h.1 hy, rfl⟩, fun hu => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ?_⟩⟩
  obtain ⟨z, hz, e⟩ := hu.2.2
  have hyn : y ∈ nonunitsIn R := ⟨hy, fun hu' => hn ⟨⟨y, hy, rfl⟩, hu.2.1, ⟨y⁻¹, hu'.2.2, map_inv₀ i y⟩⟩⟩
  exact absurd ⟨h.1 hy, fun e0 => hu.2.1 (by simp [e0]), by rw [← map_inv₀] at e; rw [← i.injective e]; exact hz⟩ (h.2 hyn).2

theorem map_mem_span_image {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ S) {G : Set K} {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) : i x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (i '' G) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have hr : i r ∈ S := h ⟨r, r.2, rfl⟩
    have e : i (r • a) = (⟨i r, hr⟩ : S) • i a := by
      show i ((r : K) * a) = i r * i a
      exact map_mul i _ _
    rw [e]; exact smul_mem _ _ ha

theorem span_image_eq_span_singleton_of_eq {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ S) {G : Set K} {a : K}
    (e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {a}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (i '' G) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {i a} := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset
    rintro _ ⟨g, hg, rfl⟩
    have h1 : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {a} := by rw [← e]; exact mem_span_of_mem hg
    simpa [Set.image_singleton] using map_mem_span_image i h h1
  · apply span_subset_span_of_subset
    rw [Set.singleton_subset_iff]
    have h1 : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G := by rw [e]; exact mem_span_singleton_self R a
    exact map_mem_span_image i h h1

theorem pullbackIdeal_apply_of_dominates (hv : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀} (h₀ : R₀ ∈ X)
    {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) (hd : Dominates z (R₀.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, hdR, f, hf, rfl⟩
    have := hv.dom_eq hX hR h₀ (isLocalSubalgebra_comap i hz) (dominates_comap_of_dominates_map i hdR) (dominates_comap_of_dominates_map i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h₀, hd, f, hf, rfl⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem pullback_principalIdeal_of_dominates {W : ModelSpace vk K} {S R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ W) (hd : Dominates S R₀) (f : K) :
    pullback W (principalIdeal f) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {f} := by
  unfold pullback
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset; rintro g ⟨R, -, hd', hg⟩
    exact span_subset_span_of_le hd'.1 hg
  · apply span_subset_span_of_subset; rw [Set.singleton_subset_iff]
    exact mem_span_of_mem ⟨R₀, h0, hd, mem_span_singleton_self _ f⟩

theorem one_mem_monomials {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} (h : π z ⊆ z) : (1 : K) ∈ monomials π z :=
  ⟨z.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, mem_span_singleton_iff_exists_mul_eq.2 ⟨⟨f, h hf⟩, by simp⟩⟩⟩

theorem principalIdeal_mul (a b : K) : principalIdeal (vk := vk) (a * b) = idealMul (principalIdeal a) (principalIdeal b) := by
  funext R
  rw [idealMul_apply_of_eq_span (G := {a}) (H := {b}) rfl rfl, Set.singleton_mul_singleton]; rfl

theorem principalIdeal_one : principalIdeal (vk := vk) (1 : K) = fun (R : Subalgebra vk.integer K) => (R : Set K) := by
  funext R; exact span_singleton_one
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
