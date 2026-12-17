import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.DifferentialPresentation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Torsion
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

section
variable {V W : Type*} [CommRing V] [CommRing W] [Algebra V W]

noncomputable def lift (W : Type*) [CommRing W] (R : Subalgebra ℤ V) : (R →₀ W) →ₗ[W] (V →₀ W) :=
  Finsupp.lmapDomain W W (Subtype.val : R → V)

@[simp] theorem lift_single (R : Subalgebra ℤ V) (r : R) (w : W) :
    lift W R (Finsupp.single r w) = Finsupp.single (r : V) w := Finsupp.mapDomain_single

end
end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
