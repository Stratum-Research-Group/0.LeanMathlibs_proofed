import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal

universe u w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.isAdicComplete_of_pow_eq_bot {D : Type*} [CommRing D] (dd : Ideal D) (N : ℕ) (h : dd ^ N = ⊥) :
    IsAdicComplete dd D where
  haus' x hx := by
    have := hx N
    rwa [h, Submodule.bot_smul, SModEq.bot] at this
  prec' f hf := by
    refine ⟨f N, fun {n} => ?_⟩
    rcases le_total n N with hn | hn
    · exact hf hn
    · have := hf hn
      rw [h, Submodule.bot_smul, SModEq.bot] at this
      rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.isAdicClosed_self {D : Type*} [CommRing D] (I : Ideal D) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsAdicClosed I I := by
  apply le_antisymm
  · refine (iInf_le _ 1).trans ?_
    rw [pow_one, sup_idem]
  · exact le_iInf fun _ => le_sup_left

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.ringHom_ext_mod_nilpotent {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {D : Type u} [CommRing D] (a : D) (N : ℕ) (haN : a ^ N = 0) (hpD : ∃ M : ℕ, (p : D) ^ M ∈ Ideal.span {a})
    (f g : S →+* D)
    (ht : ∀ i, f (C.coord i) = g (C.coord i)) (hI : ∀ s, f s - g s ∈ Ideal.span {a}) : f = g := by
  have hN : (Ideal.span {a}) ^ N = ⊥ := by
    rw [Ideal.span_singleton_pow, haN, Ideal.span_singleton_eq_bot]
  have hc := isAdicComplete_of_pow_eq_bot (Ideal.span {a}) N hN
  apply (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting.{u, w} p hp.out S n (fun i => C.coord i) C.fpair D (Ideal.span {a})
    (Submodule.fg_span_singleton _) hc hpD
    (Ideal.span {a}) le_rfl (isAdicClosed_self _)).1
  exact Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.2 (hI s)) (funext ht))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.ringHom_ext_mod_nilpotent_of_natCast_eq_zero {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    {D : Type u} [CommRing D] (a : D) (N : ℕ) (haN : a ^ N = 0) (hpD : (p : D) = 0) (f g : S →+* D)
    (ht : ∀ i, f (C.coord i) = g (C.coord i)) (hI : ∀ s, f s - g s ∈ Ideal.span {a}) : f = g :=
  ringHom_ext_mod_nilpotent C a N haN ⟨1, by rw [pow_one, hpD]; exact Ideal.zero_mem _⟩ f g ht hI

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift
