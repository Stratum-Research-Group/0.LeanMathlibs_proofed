import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerEval
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  WittVector

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

variable (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.teichmullerPair : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.ReductionWithLiftedGenerators (fun i => C.coord i)
    (Ideal.span {((p : ℕ) : WittVector p O)} : Ideal (WittVector p O)) :=
  ⟨((quotientPEquiv (p := p) (O := O)).symm.toRingHom.comp τ,
      fun i => WittVector.teichmuller p (τ (C.coord i))), fun i => by
    apply (quotientPEquiv (p := p) (O := O)).injective
    simp [quotientPEquiv_mk]⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.teichmullerLift : S →+* WittVector p O := Classical.choose ((toReductionWithLiftedGenerators_bijective C).2 (teichmullerPair C τ))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.toReductionWithLiftedGenerators_teichmullerLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.toReductionWithLiftedGenerators (fun i => C.coord i)
    (Ideal.span {((p : ℕ) : WittVector p O)} : Ideal (WittVector p O)) (teichmullerLift C τ) = teichmullerPair C τ :=
  Classical.choose_spec ((toReductionWithLiftedGenerators_bijective C).2 (teichmullerPair C τ))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.isTeichmullerLift_teichmullerLift : IsTeichmullerLift C τ (teichmullerLift C τ) := by
  have h := toReductionWithLiftedGenerators_teichmullerLift C τ
  constructor
  · refine RingHom.ext fun s => ?_
    have h1 := RingHom.congr_fun (congrArg (fun q => q.1.1) h) s
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.toReductionWithLiftedGenerators, teichmullerPair, RingHom.comp_apply] at h1
    have h2 := congrArg (quotientPEquiv (p := p) (O := O)) h1
    rw [quotientPEquiv_mk] at h2
    simpa using h2
  · intro i
    exact congrFun (congrArg (fun q => q.1.2) h) i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift.eq_of_isTeichmullerLift (j1 j2 : S →+* WittVector p O) (h1 : IsTeichmullerLift C τ j1) (h2 : IsTeichmullerLift C τ j2) :
    j1 = j2 := by
  apply (toReductionWithLiftedGenerators_bijective C).1
  refine Subtype.ext (Prod.ext (RingHom.ext fun s => ?_) (funext fun i => ?_))
  · apply (quotientPEquiv (p := p) (O := O)).injective
    show quotientPEquiv (Ideal.Quotient.mk _ (j1 s)) = quotientPEquiv (Ideal.Quotient.mk _ (j2 s))
    rw [quotientPEquiv_mk, quotientPEquiv_mk]
    exact (RingHom.congr_fun h1.1 s).trans (RingHom.congr_fun h2.1 s).symm
  · show j1 (C.coord i) = j2 (C.coord i)
    rw [h1.2 i, h2.2 i]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (n : ℕ) (S : Type w) [CommRing S] : ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
  fun C τ => ⟨TeichmullerLift.teichmullerLift C τ, TeichmullerLift.isTeichmullerLift_teichmullerLift C τ,
    fun j hj => TeichmullerLift.eq_of_isTeichmullerLift C τ j _ hj (TeichmullerLift.isTeichmullerLift_teichmullerLift C τ)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : TeichmullerLiftIsChartLift V n S := by
  intro C τ j ht hj
  refine ⟨⟨fun i _ => ⟨1, isUnit_one, by rw [mul_one]; exact hj.2 i⟩, ht.1, ht.2⟩, ?_⟩
  have hDefiningEquation : j (C.definingEquation p) = (p : WittVector p O) - WittVector.teichmuller p (boundaryMonomialAt C τ) * j C.g := by
    simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, boundaryMonomialAt, map_prod, hj.2]
  rw [hDefiningEquation]
  exact isDistinguishedSubTeichmuller V _ _ ht.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
