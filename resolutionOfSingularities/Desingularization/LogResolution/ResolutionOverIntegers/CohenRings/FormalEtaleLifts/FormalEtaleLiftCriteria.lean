import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AdicLiftingCharP

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem formalEtaleLiftUnique (p : ℕ) : FormalEtaleLiftUnique.{u} p := by
  intro S _ d t hS D _ dd I hT f g ht hI
  obtain ⟨-, hc, ⟨N, hN⟩, hIdd, -⟩ := hT
  haveI : IsHausdorff dd D := hc.toIsHausdorff
  apply NilpotentLifting.injective_toReductionWithLiftedGenerators (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis hS.2.2) dd hN I hIdd
  exact Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr (hI s)) (funext ht))

theorem formalEtaleLiftExists_of_formalEtaleLiftBijective (p : ℕ) (h : FormalEtaleLiftBijective.{u} p) : FormalEtaleLiftExists.{u} p := by
  intro S _ d t hS D _ dd I hT φ0 a ha
  obtain ⟨hfg, hc, hN, hIdd, hcl⟩ := hT
  have := hc
  obtain ⟨f, hf⟩ := (h S d t hS D dd hfg hc hN I hIdd hcl).2 ⟨(φ0, a), ha⟩
  exact ⟨f, congrArg (fun q => q.1.1) hf, fun i => congrFun (congrArg (fun q => q.1.2) hf) i⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness
