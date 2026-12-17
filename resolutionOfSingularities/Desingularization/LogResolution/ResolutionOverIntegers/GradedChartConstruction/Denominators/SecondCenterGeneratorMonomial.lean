import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe u

namespace DominationUniqueness

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem eq_of_dominates_of_isNormalVariety {X : PointSpace k K} (hX : IsNormalVariety X) {R R1 R2 : Subalgebra k K}
    (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) (h1 : R1 ∈ X) (h2 : R2 ∈ X)
    (hd1 : Dominates R R1) (hd2 : Dominates R R2) : R1 = R2 := by
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn R ((a : K) + ((1 - a : R) : K)) := by
      rw [show (a : K) + ((1 - a : R) : K) = 1 by push_cast; ring]
      exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_one R
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (1 - a)).1 h)
  let L : LocalSubring K := LocalSubring.mk R.toSubring (isLocalRing := inferInstanceAs (IsLocalRing R))
  obtain ⟨B, hle, hlh⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := ⟨B.toSubring.toSubsemiring, fun c => hle (R.algebraMap_mem c)⟩
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O R := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (R := R) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  exact hX.2 R1 h1 R2 h2 O hval ⟨hd1.1.trans hdom.1, hd1.2.trans hdom.2⟩
    ⟨hd2.1.trans hdom.1, hd2.2.trans hdom.2⟩

theorem mem_radicalIn_iff {R : Subalgebra k K} {j : K} (hj : j ∈ R) {x : K} (hx : x ∈ R) :
    x ∈ radicalIn R {j} ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨j, hj⟩ : R)}).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hn)
    exact Ideal.mem_span_singleton'.2 ⟨a, Subtype.ext ha⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hx, n, SetLike.mem_coe.2 (Submodule.mem_span_singleton.2 ⟨a, ?_⟩)⟩
    exact congrArg Subtype.val ha

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

end DominationUniqueness

variable (k : Type u) [CommRing k]

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DominationUniqueness in
theorem secondCenterGeneratorMonomial : SecondCenterGeneratorMonomial k := by
  intro K K' _ _ _ _ _ _ F₀ l X' J R R1 hloc hQ hR1 hD j hj hj0 hdiv
  have hJsub : J R1 ⊆ R1 := by
    obtain ⟨A, hA, hsub, hRA⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.exists_isNormalAffineChart_of_mem_space X'.F hR1
    obtain ⟨S, -, hSA, -, hS⟩ := hQ.1 A hA hsub
    rw [hS R1 hRA]
    exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.spanIn_subset (hSA.trans (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hRA))
  have hjR : j ∈ R := hD.1 (hJsub hj)
  refine ⟨hjR, hj0, ?_⟩
  have hspan : ∀ y ∈ spanIn R1 (J R1), y ∈ spanIn R {j} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem g hg =>
      refine SetLike.mem_coe.2 (Submodule.mem_span_singleton.2 ⟨⟨g / j, hdiv g hg⟩, ?_⟩)
      show g / j * j = g
      field_simp
    | zero => exact SetLike.mem_coe.2 (Submodule.zero_mem _)
    | add x y _ _ hx hy => exact SetLike.mem_coe.2 (Submodule.add_mem _ hx hy)
    | smul r x _ hx =>
      have := Submodule.smul_mem (Submodule.span R {j}) (⟨r, hD.1 r.2⟩ : R) (SetLike.mem_coe.1 hx)
      exact SetLike.mem_coe.2 this
  intro x hx
  have key := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_ideal_of_mem_spanIn (R' := R) le_rfl (Ideal.span {(⟨j, hjR⟩ : R)}).radical
    (S := {f | ∃ R' ∈ X'.F.X, Dominates R R' ∧ f ∈ X'.F.π R'}) ?_ x hx
  · obtain ⟨hxR, hxQ⟩ := key
    exact (mem_radicalIn_iff hjR hxR).2 hxQ
  rintro f ⟨R', hR', hDR', hf⟩
  obtain rfl : R' = R1 := eq_of_dominates_of_isNormalVariety X'.F.var hloc hR' hR1 hDR' hD
  have hfp : f ∈ pullback X'.F.X X'.F.π R' :=
    SetLike.mem_coe.2 (Submodule.subset_span ⟨R', hR', dominates_refl R', hf⟩)
  obtain ⟨hfR1, n, hn⟩ := hQ.2.2 R' hR' hfp
  have hfR : f ∈ R := hD.1 hfR1
  exact ⟨hfR, (mem_radicalIn_iff hjR hfR).1 ⟨hfR, n, hspan _ hn⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
