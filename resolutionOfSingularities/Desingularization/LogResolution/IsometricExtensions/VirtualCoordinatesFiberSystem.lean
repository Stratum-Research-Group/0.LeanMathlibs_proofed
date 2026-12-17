import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesOfFiberSystem
import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem virtualCoordinatesIsFiberSystem {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : VirtualCoordinatesIsFiberSystem k p := by
  intro L P _ _ _ _ _ n η Φ hVC _hSm
  haveI : CharP L p := TwistedDerivationPBasis.charP_of_algebra p k L
  refine ⟨?_, ?_⟩
  · intro t ht
    exact TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p hVC t t (TwistedDerivationPBasis.isPBasis_char_of_isPBasis p ht)
      (fun j => Or.inr ⟨j, rfl⟩)
  · intro j b y hrel hb
    exact VirtualCoordinateFiberSystem.exists_isFiberSystem_restrictToFiber hVC j b y hrel hb

theorem fiberSystemBaseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : FiberSystemBaseChangeAndVolume k p := by
  intro L P _ _ _ _ _ m B y η Ψ _ hrel hfib _hSm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _ _ _ i hi
    exact VirtualCoordinateFiberSystem.exists_isFiberSystem_map hfib Q i hi
  · intro y' hy'
    exact VirtualCoordinateFiberSystem.isFiberSystem_of_isRelativePBasis (p := p) hfib hy'
  · intro Ψ' hc
    exact VirtualCoordinateFiberSystem.norm_jacobianAtOrigin_le_and_isFiberSystem hfib Ψ' hc
  · intro hB Φ hVC
    subst hB
    exact VirtualCoordinateFiberSystem.isVirtualCoordinates_of_isFiberSystem hfib hrel Φ hVC

end Desingularization.LogResolution.FiberSystems
