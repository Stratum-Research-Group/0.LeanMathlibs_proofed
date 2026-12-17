import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgebraicOverPrimeField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdjoinDenseConnectedness
open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [Algebra C S]
  [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

def baseFieldImage (p : ℕ) [Fact p.Prime] (C S : Type u) [Field C] [NormedField S] [Algebra C S] [IsAlgClosed C]
    [Algebra (ZMod p) S] [Algebra (ZMod p) C] : IntermediateField (algebraicClosure (ZMod p) S) S :=
  Subfield.toIntermediateField (algebraMap C S).fieldRange fun c =>
    mem_range_of_isAlgebraic_zmod (p := p) (algebraMap C S) (mem_algebraicClosure_iff.mp c.2)

theorem isAlgClosed_baseFieldImage : IsAlgClosed (baseFieldImage p C S) := by
  let f : C →+* baseFieldImage p C S :=
    { toFun := fun c => ⟨algebraMap C S c, c, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf : Function.Bijective f := ⟨fun a b h => (algebraMap C S).injective
    (congrArg Subtype.val h), fun ⟨x, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
  exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective f hf)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
