import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
section
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique.ringHom_eq_of_isLocalization_int {Λ : Type u} [CommRing Λ] (M : Submonoid ℤ) [Algebra ℤ Λ]
    [IsLocalization M Λ] {B : Type*} [Semiring B] (f g : Λ →+* B) : f = g :=
  IsLocalization.ringHom_ext M (RingHom.ext_int _ _)

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.liftsModDistinguishedUnique_of_isLocalization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] (M : Submonoid ℤ)
    [Algebra ℤ Λ] [IsLocalization M Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ :=
  fun _ _ f g _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique.ringHom_eq_of_isLocalization_int M f g

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
