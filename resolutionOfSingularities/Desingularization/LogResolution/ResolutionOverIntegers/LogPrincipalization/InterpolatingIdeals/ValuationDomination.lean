import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  fun _ hx => (Submodule.span_le.2 h) hx

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have : (⟨(r : K), hle r.2⟩ : R') • x ∈ Submodule.span R' S := Submodule.smul_mem _ _ a
    exact this

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (hle : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le hle)) (spanIn_subset_of_subset_spanIn (subset_spanIn.trans subset_spanIn))

theorem mem_spanIn_singleton_iff {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem exists_ne_zero_of_mem_spanIn {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) (h0 : x ≠ 0) :
    ∃ s ∈ S, s ≠ 0 := by
  by_contra H
  push Not at H
  have hsub : spanIn R S ⊆ spanIn R {0} :=
    spanIn_subset_of_subset_spanIn fun s hs => by rw [H s hs]; exact Submodule.zero_mem _
  obtain ⟨c, -, e⟩ := mem_spanIn_singleton_iff.1 (hsub hx)
  exact h0 (by rw [e, mul_zero])

theorem exists_valuation_dominates_of_isLocalSubalgebra {R : Subalgebra k K} (h : IsLocalSubalgebra R) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  have hu : ∀ y (hy : y ∈ R), IsUnitIn R y → IsUnit (⟨y, hy⟩ : R.toSubring) := fun y hy hu =>
    isUnit_iff_exists_inv.2 ⟨⟨y⁻¹, hu.2.2⟩, Subtype.ext (mul_inv_cancel₀ hu.2.1)⟩
  have : IsLocalRing R.toSubring := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨x, hx⟩ := a
    rcases h x hx with h1 | h1
    · exact Or.inl (hu x hx h1)
    · exact Or.inr (hu (1 - x) (sub_mem (one_mem _) hx) h1)
  obtain ⟨B, hB⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  obtain ⟨hle, hl⟩ := hB
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro f ⟨hfR, hn⟩
  refine ⟨hle hfR, fun hO => hn ?_⟩
  have hU : IsUnit (Subring.inclusion hle ⟨f, hfR⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hO.2.2⟩, Subtype.ext ?_⟩
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ hO.2.1
  have hU' := hl.map_nonunit _ hU
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hU'
  have e : f * (g : K) = 1 := congrArg Subtype.val hg
  have hf0 : f ≠ 0 := hO.2.1
  have hg' : (g : K) = f⁻¹ := eq_inv_of_mul_eq_one_right e
  exact ⟨hfR, hf0, hg' ▸ g.2⟩

theorem eq_of_dominates_of_isLocalSubalgebra {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K} (h : IsLocalSubalgebra R) {c c' : Subalgebra k K}
    (hc : c ∈ X) (hc' : c' ∈ X) (d : Dominates R c) (d' : Dominates R c') : c = c' := by
  obtain ⟨O, hO, hOR⟩ := exists_valuation_dominates_of_isLocalSubalgebra h
  exact hX.2 c hc c' hc' O hO (dominates_trans hOR d) (dominates_trans hOR d')

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
