import Desingularization.SeparableResidueExtensions.ResidueSubfield
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatum
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation

theorem exists_norm_one_transcendental_residue_of_isSmallSet {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (B : Subfield Q) (S : Set Q)
    (hBS : (B : Set Q) ⊆ S) (hS : Desingularization.SemistableReduction.AffinoidFrames.IsSmallSet S) :
    ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (Desingularization.NilpotentDerivations.PrimitiveElements.residueSubfield B.subtype) (Desingularization.NilpotentDerivations.PrimitiveElements.residue u) := by
  classical
  set F := Desingularization.NilpotentDerivations.PrimitiveElements.residueSubfield B.subtype
  have hF : Cardinal.mk F ≤ Cardinal.mk S := by
    have h1 : Cardinal.mk F ≤ Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.integralSubring B.subtype) :=
      Cardinal.mk_le_of_surjective (f := Desingularization.NilpotentDerivations.PrimitiveElements.integralResidueToSubfield B.subtype) (by
        rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨a, rfl⟩)
    have h2 : Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.integralSubring B.subtype) ≤ Cardinal.mk B := Cardinal.mk_subtype_le _
    have h3 : Cardinal.mk B ≤ Cardinal.mk S := Cardinal.mk_le_mk_of_subset hBS
    exact h1.trans (h2.trans h3)
  have hlt : max (Cardinal.mk F) Cardinal.aleph0 < Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q) :=
    max_lt (lt_of_le_of_lt hF hS.1) hS.2
  have hex : ∃ θ : Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q, ¬ IsAlgebraic F θ := by
    by_contra hall
    push Not at hall
    have : Module.IsTorsionFree F (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    have hle : Cardinal.mk (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) ≤ max (Cardinal.mk F) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max F _
    have heq : Cardinal.mk (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) = Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q) := by
      refine Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun θ => ?_)
      exact mem_algebraicClosure_iff.2 (hall θ)
    exact absurd (heq ▸ hle) (not_le.2 hlt)
  obtain ⟨θ, hθ⟩ := hex
  obtain ⟨x, hx, rfl⟩ := Desingularization.NilpotentDerivations.PrimitiveElements.exists_norm_le_one_residue_eq θ
  refine ⟨x, (Desingularization.NilpotentDerivations.PrimitiveElements.residue_ne_zero_iff hx).1 ?_, hθ⟩
  intro h0
  exact hθ (h0 ▸ isAlgebraic_zero)

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation
