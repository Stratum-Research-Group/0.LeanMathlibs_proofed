import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleEvaluationLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingFiniteness
open MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.etale_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T) :
    (e : S →+* T).Etale := by
  have h : (RingHom.id S).Etale := by
    rw [show RingHom.id S = algebraMap S S from rfl, RingHom.etale_algebraMap]
    infer_instance
  have := RingHom.Etale.respectsIso.1 (RingHom.id S) e h
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.Etale.formallyEtale {S T : Type*} [CommRing S] [CommRing T] {f : S →+* T} (h : f.Etale) :
    f.FormallyEtale := by
  algebraize [f]
  have : Algebra.Etale S T := h
  exact Algebra.Etale.formallyEtale

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.Etale.finitePresentation {S T : Type*} [CommRing S] [CommRing T] {f : S →+* T} (h : f.Etale) :
    f.FinitePresentation := by
  algebraize [f]
  have : Algebra.Etale S T := h
  exact Algebra.Etale.finitePresentation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T) :
    (e : S →+* T).FormallyEtale := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.Etale.formallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.etale_ringEquiv e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.basicOpen_eq_top_of_isUnit {S : Type*} [CommRing S] {u : S} (hu : IsUnit u) :
    PrimeSpectrum.basicOpen u = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [PrimeSpectrum.mem_basicOpen]
  exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.isNoetherianRing_intLocalizationAtPrime : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) _
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.isNoetherianRing_nodeRing : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) := inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.finiteType_nodeRing : (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R)).FiniteType := by
  rw [show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R) =
    (Ideal.Quotient.mk _).comp
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) from rfl]
  refine RingHom.FiniteType.comp
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) ?_
  rw [RingHom.finiteType_algebraMap]
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingFiniteness
