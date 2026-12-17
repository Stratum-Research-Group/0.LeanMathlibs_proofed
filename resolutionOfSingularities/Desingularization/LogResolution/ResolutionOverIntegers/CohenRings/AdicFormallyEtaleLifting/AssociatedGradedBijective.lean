import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FrobeniusComap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

open IsLocalRing

theorem associatedGraded_bijective_of_ringKrullDim_eq.{u} (hbb : KrullDimAssociatedGradedEq.{u}) (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (F : IdealFiltration A) (hF1 : F.F 1 ≤ maximalIdeal A)
    (hN : IsNoetherianRing (extendedReesAlgebra F)) {G : Type*} [CommRing G] [IsDomain G]
    (γ : G →+* associatedGraded F) (hγ : Function.Surjective γ)
    (hdim : ringKrullDim G = ringKrullDim A) (hfin : ringKrullDim A < ⊤) :
    Function.Bijective γ := by
  have hgr := hbb A F hF1 hN
  refine ⟨injective_of_surjective_of_ringKrullDim_eq γ hγ ?_ (hdim ▸ hfin), hγ⟩
  rw [hgr, hdim]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension
