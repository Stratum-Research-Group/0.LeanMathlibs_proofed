import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.AdicCompletion.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  WittVector

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.pow_le_ker_constantCoeff (m : ℕ) :
    Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) ≤
      RingHom.ker (constantCoeff : WittVector p O →+* O) := by
  rw [ker_constantCoeff]
  exact Ideal.pow_le_self (Nat.succ_ne_zero m)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.constantCoeffOfQuotientPow (m : ℕ) :
    WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)} ^ (m + 1) →+* O :=
  Ideal.Quotient.lift _ (constantCoeff : WittVector p O →+* O) (fun _ ha => pow_le_ker_constantCoeff m ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.constantCoeffOfQuotientPow_mk (m : ℕ) (a : WittVector p O) :
    constantCoeffOfQuotientPow (O := O) m (Ideal.Quotient.mk _ a) = constantCoeff a := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.isAdicClosed_span_natCast :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsAdicClosed (Ideal.span {((p : ℕ) : WittVector p O)} : Ideal (WittVector p O))
      (Ideal.span {((p : ℕ) : WittVector p O)}) := by
  apply le_antisymm
  · refine (iInf_le _ 1).trans ?_
    rw [pow_one, sup_idem]
  · exact le_iInf fun _ => le_sup_left

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.quotientPEquiv :
    (WittVector p O ⧸ Ideal.span {((p : ℕ) : WittVector p O)}) ≃+* O :=
  WittVector.quotientPEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.quotientPEquiv_mk (a : WittVector p O) :
    quotientPEquiv (p := p) (O := O) (Ideal.Quotient.mk _ a) = constantCoeff a :=
  WittVector.quotientPEquiv_mk a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.toReductionWithLiftedGenerators_bijective (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) :
    Function.Bijective (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.toReductionWithLiftedGenerators (fun i => C.coord i)
      (Ideal.span {((p : ℕ) : WittVector p O)} : Ideal (WittVector p O))) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.coord i) C.fpair (WittVector p O)
    (Ideal.span {((p : ℕ) : WittVector p O)})
    (Submodule.fg_span_singleton _) inferInstance
    ⟨1, by rw [pow_one]; exact Ideal.mem_span_singleton_self _⟩
    (Ideal.span {((p : ℕ) : WittVector p O)}) le_rfl isAdicClosed_span_natCast

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift
