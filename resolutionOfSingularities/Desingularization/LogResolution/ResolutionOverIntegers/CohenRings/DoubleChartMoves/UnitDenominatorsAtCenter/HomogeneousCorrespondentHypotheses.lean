import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedChartResidueMaps
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsHomogeneousCorrespondent (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek), DenominatorsHaveSameWeight CD →
    ∀ w (x : TD.Kh), x ∈ CD.D.R → x ∈ TD.T.F.G.pc w →
      ∃ xb : CD.D.Rb, (xb : TD.Kb) ∈ TD.T.Fb.G.pc w ∧ CorrespondModUniformizer TD CD.g CD.hb x xb

def CorrespondModUniformizerMul (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (g : TD.AA) (hb : TD.AAb) (x y : TD.Kh) (xb yb : TD.Kb),
    CorrespondModUniformizer TD g hb x xb → CorrespondModUniformizer TD g hb y yb → CorrespondModUniformizer TD g hb (x * y) (xb * yb)

def EqOneOfCorrespondOne (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek) (z : CD.D.Rb),
    CorrespondModUniformizer TD CD.g CD.hb 1 (z : TD.Kb) → Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) z = 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence
