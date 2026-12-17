import Desingularization.LogResolution.IsometricExtensions.GenericTaylorFiberSystem
universe u

namespace Desingularization.LogResolution.FiberSystems

theorem fiberSystemHomogeneous_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} (hV : FiberSystemBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    FiberSystemHomogeneous k :=
  Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.fiberSystemHomogeneous_of_baseChangeAndVolume hV hL

theorem genericTaylorFiberSystem_of_baseChangeAndVolume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p)
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : GenericTaylorFiberSystem k p :=
  Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.genericTaylorFiberSystem_of_baseChangeAndVolume hV hL

end Desingularization.LogResolution.FiberSystems
