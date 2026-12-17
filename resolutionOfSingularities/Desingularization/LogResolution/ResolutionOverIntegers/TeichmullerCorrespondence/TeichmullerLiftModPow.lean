import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart WittVector

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem pow_le_ker_constantCoeff (m : ℕ) : Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) ≤
    RingHom.ker (constantCoeff : WittVector p O →+* O) := by
  rw [ker_constantCoeff]
  exact Ideal.pow_le_self (Nat.succ_ne_zero m)

noncomputable def quotientConstantCoeff (m : ℕ) :
    WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) →+* O :=
  Ideal.Quotient.lift _ (constantCoeff : WittVector p O →+* O) (fun _ ha => pow_le_ker_constantCoeff m ha)

theorem quotientConstantCoeff_mk (m : ℕ) (a : WittVector p O) :
    quotientConstantCoeff (O := O) m (Ideal.Quotient.mk _ a) = constantCoeff a := rfl

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift
