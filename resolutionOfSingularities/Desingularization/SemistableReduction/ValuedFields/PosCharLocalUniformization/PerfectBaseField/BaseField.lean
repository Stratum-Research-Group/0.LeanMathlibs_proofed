import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.PerfectBaseField.FiniteSeparableExtension
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField

abbrev BaseField (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : Type u :=
  ↥(@algebraicClosure (ZMod p) k _ _ (ZMod.algebra k p))

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

instance BaseField.instCharPBaseField : CharP (BaseField k p) p :=
  (RingHom.charP_iff (algebraMap (BaseField k p) k) (algebraMap (BaseField k p) k).injective p).2 inferInstance

instance BaseField.instInfinitePerfectFieldBaseField : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField (BaseField k p) := by
  letI := ZMod.algebra k p
  haveI : PerfectField (BaseField k p) := Algebra.IsAlgebraic.perfectField (ZMod p)
  exact Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.of_perfectField _

theorem norm_eq (p : ℕ) [Fact p.Prime] [CharP k p] {P : Type*} [NormedField P] (φ : BaseField k p →+* P)
    {c : BaseField k p} (hc : c ≠ 0) : ‖φ c‖ = 1 := by
  letI := ZMod.algebra k p
  have hc' : IsAlgebraic (ZMod p) c := Algebra.IsAlgebraic.isAlgebraic c
  let F := IntermediateField.adjoin (ZMod p) ({c} : Set (BaseField k p))
  haveI : FiniteDimensional (ZMod p) F := IntermediateField.adjoin.finiteDimensional hc'.isIntegral
  haveI : Finite F := Module.finite_of_finite (ZMod p)
  let z : F := ⟨c, IntermediateField.mem_adjoin_simple_self _ c⟩
  have hz : z ≠ 0 := fun h => hc (congrArg Subtype.val h)
  exact norm_map_of_finite (φ.comp F.val.toRingHom) hz

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField
