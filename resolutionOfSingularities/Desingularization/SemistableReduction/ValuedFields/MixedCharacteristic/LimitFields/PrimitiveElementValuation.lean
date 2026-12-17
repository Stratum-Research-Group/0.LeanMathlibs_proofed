import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.PrimitiveElementOfFinite
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValueGroupQuotientFinite
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.AlgClosedTilt
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem primitiveElement_valuation : ExistsPrimitiveElement.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H hfin hdense
  have : IsAlgClosed k := H.ground.1
  have hG' := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) H.ground
  have : IsAlgClosed (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) := hG'.1
  obtain ⟨d₀, B⟩ := H.basis
  have hK0L : baseField k τb ≤ L := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact B.mem i)
  obtain ⟨θ, hθ, hsep, hd⟩ := exists_primitiveElement_of_finite p (Or.inr hG') (Fb := fiber k τb)
    (KK := lattice (baseField k τb) τb) (LL := lattice L τb)
    (boundedField_le_limitField H.iK.tau) (limitField_mono hK0L) hdense (fun z hz => limitField_isClosed H.iK hz) hfin
    (fun a : Fin n → Fin p => monomialBound τb 0 a)
    (fun a => inclusion_mem_lattice (prod_mem fun i _ => pow_mem (by simpa [tiltPthRoot] using H.iK.tau i) _))
    H.derivationBasisL.gen
  exact ⟨θ, hθ, hsep, hd⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
