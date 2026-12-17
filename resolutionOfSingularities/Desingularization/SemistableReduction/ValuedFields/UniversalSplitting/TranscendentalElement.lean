import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PrimitiveElementData
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ReductionData
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

theorem exists_transcendental {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (B : Subfield Q) (S : Set Q)
    (hBS : (B : Set Q) ⊆ S) (hS : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsSmall S) :
    ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (residueFieldMap B.subtype) (restriction u) := by
  classical
  set F := residueFieldMap B.subtype
  have hF : Cardinal.mk F ≤ Cardinal.mk S := by
    have h1 : Cardinal.mk F ≤ Cardinal.mk (IntegralSubring B.subtype) :=
      Cardinal.mk_le_of_surjective (f := reductionMapField B.subtype) (by
        rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨a, rfl⟩)
    have h2 : Cardinal.mk (IntegralSubring B.subtype) ≤ Cardinal.mk B := Cardinal.mk_subtype_le _
    have h3 : Cardinal.mk B ≤ Cardinal.mk S := Cardinal.mk_le_mk_of_subset hBS
    exact h1.trans (h2.trans h3)
  have hlt : max (Cardinal.mk F) Cardinal.aleph0 < Cardinal.mk (residueRing Q) :=
    max_lt (lt_of_le_of_lt hF hS.1) hS.2
  have hex : ∃ θ : residueRing Q, ¬ IsAlgebraic F θ := by
    by_contra hall
    push Not at hall
    have : Module.IsTorsionFree F (algebraicClosure F (residueRing Q)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    have hle : Cardinal.mk (algebraicClosure F (residueRing Q)) ≤ max (Cardinal.mk F) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max F _
    have heq : Cardinal.mk (algebraicClosure F (residueRing Q)) = Cardinal.mk (residueRing Q) := by
      refine Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun θ => ?_)
      exact mem_algebraicClosure_iff.2 (hall θ)
    exact absurd (heq ▸ hle) (not_le.2 hlt)
  obtain ⟨θ, hθ⟩ := hex
  obtain ⟨x, hx, rfl⟩ := exists_residue θ
  refine ⟨x, (residue_ne_zero_iff hx).1 ?_, hθ⟩
  intro h0
  exact hθ (h0 ▸ isAlgebraic_zero)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
