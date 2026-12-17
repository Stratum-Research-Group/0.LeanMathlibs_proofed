import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormOnAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ConnectednessViaRationalPoints
open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [Algebra C S]
  [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

def completion (p : ℕ) [Fact p.Prime] (C S : Type u) [Field C] [NormedField S] [Algebra C S] [IsAlgClosed C]
    [Algebra (ZMod p) S] [Algebra (ZMod p) C] : IntermediateField (_root_.algebraicClosure (ZMod p) S) S :=
  Subfield.toIntermediateField (algebraMap C S).fieldRange fun c =>
    mem_range_of_isAlgebraic (p := p) (algebraMap C S) (mem_algebraicClosure_iff.mp c.2)

theorem isAlgClosed_padicComplex : IsAlgClosed (completion p C S) := by
  let f : C →+* completion p C S :=
    { toFun := fun c => ⟨algebraMap C S c, c, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf : Function.Bijective f := ⟨fun a b h => (algebraMap C S).injective
    (congrArg Subtype.val h), fun ⟨x, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
  exact IsAlgClosed.of_ringEquiv C _ (RingEquiv.ofBijective f hf)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
