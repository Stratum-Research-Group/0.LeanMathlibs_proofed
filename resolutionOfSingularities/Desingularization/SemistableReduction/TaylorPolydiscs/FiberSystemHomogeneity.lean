import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorPolydiscGenericBaseChange
universe u

namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem fiberSystemHomogeneous_of_baseChangeVolume {k : Type u} [Field k] {p : ℕ} (hV : UniversalPolydiscFiberBaseChangeAndVolume k p) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) :
    UniversalPolydiscFiberIsHomogeneous k :=
  Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity.fiberSystemHomogeneous_of_baseChangeVolume hV hL

theorem taylorPolydiscGenericIsFiberSystem_of_volume {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : UniversalPolydiscFiberBaseChangeAndVolume k p)
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) : GenericTaylorPolydiscIsFiber k p :=
  FiberHomogeneity.taylorPolydiscGenericIsFiberSystem_of_baseChangeVolume hV hL

end Desingularization.SemistableReduction.UniversalPolydiscs
