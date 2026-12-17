import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartProductExtension
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

def LogCoordsVanishAt {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {q : ℕ} {π : IdealSheaf Λ KV} {U : PointSpace Λ KV}
    (zc : ZariskiChart q π U) (R₀ : Subalgebra Λ KV) : Prop :=
  ∀ l ∈ zc.C.xs, ((zc.xA l : zc.A) : KV) ∈ nonUnitsIn R₀

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase
