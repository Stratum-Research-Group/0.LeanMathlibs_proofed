import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem separatedDominatedUnique (k : Type u) [CommRing k] : SeparatedDominatedUnique k := by
  intro L _ _ X R R1 R2 hX hloc hR1 hR2 hd1 hd2
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn R ((a : L) + ((1 - a : R) : L)) := by
      rw [show (a : L) + ((1 - a : R) : L) = 1 by push_cast; ring]
      exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_one R
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (1 - a)).1 h)
  let LS : LocalSubring L :=
    LocalSubring.mk R.toSubring (isLocalRing := inferInstanceAs (IsLocalRing R))
  obtain ⟨B, hle, hlh⟩ := LS.exists_le_valuationSubring
  let O : Subalgebra k L := ⟨B.toSubring.toSubsemiring, fun c => hle (R.algebraMap_mem c)⟩
  have hval : ∀ x : L, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O R := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_iff_isUnit (R := R) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  exact hX.2 R1 hR1 R2 hR2 O hval ⟨hd1.1.trans hdom.1, hd1.2.trans hdom.2⟩
    ⟨hd2.1.trans hdom.1, hd2.2.trans hdom.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
