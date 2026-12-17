import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousCoverDictionaryInput
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def HomogeneousDecompositionInInvariant : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K),
    G.IsGradedSubalgebra A → ∀ f ∈ A, ∃ (s : Finset (Fin j → ℤ)) (fw : (Fin j → ℤ) → K), (∀ w, fw w ∈ A ∧ fw w ∈ G.pc w) ∧
      f = ∑ w ∈ s, fw w

def ExistsCharacterTwistOnInvariantSubalgebra (O : Type u) [CommRing O] : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K)
    (φ : A →+* O) (χ : (Fin j → ℤ) → O), G.IsGradedSubalgebra A → χ 0 = 1 → (∀ w w', χ (w + w') = χ w * χ w') →
    ∃ φ' : A →+* O, ∀ w (f : A), (f : K) ∈ G.pc w → φ' f = φ f * χ w

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb]

def ExistsTubePointOfRingHom : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (φ : Y.A a →+* O),
    φ (Y.πA a) ≠ 0 → Vp.v (φ (Y.πA a)) < 1 →
    ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, ∀ f : Y.A a, HasValue Vp ζ'.1 f (φ f)

def ChartUniformizerIsHomogeneous : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m), ∃ w, (Y.πA a : KY) ∈ Y.FY.G.pc w

def TubePointUniformizerValueInOpenUnitBall : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y) (c : O),
    HasValue Vp ζ.1 (Y.πA a : KY) c → c ≠ 0 ∧ Vp.v c < 1
end

noncomputable def torusCharacterSeries {N : ℕ} (w : Fin N → ℤ) : MvPowerSeries (Fin N) ℤ :=
  (∏ i, (1 + MvPowerSeries.X i) ^ (w i).toNat) *
    MvPowerSeries.invOfUnit (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ) ^ (-w i).toNat) 1

def TorusPresentationEqTorusSeries : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j)
    (tor : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation G tor → ∃ h : tor.N = j, ∀ (l : Fin j → ℤ) (f : K),
      f ∈ G.pc l →
      tor.τ f = MvPowerSeries.C f * MvPowerSeries.map (Int.castRingHom K) (torusCharacterSeries (fun i => l (Fin.cast h i)))

def EvalTorusSeriesEqCharacter (O : Type u) [CommRing O] : Prop :=
  ∀ {N : ℕ} (ψ : MvPowerSeries (Fin N) O →+* O) (g : Fin N → Oˣ), (∀ i, ψ (MvPowerSeries.X i) = g i - 1) →
    (∀ c, ψ (MvPowerSeries.C c) = c) → ∀ w : Fin N → ℤ,
      ψ (MvPowerSeries.map (Int.castRingHom O) (torusCharacterSeries w)) = ((∏ i, g i ^ w i : Oˣ) : O)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
