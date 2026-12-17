import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AtlasChartPairs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousCoverDictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartMixedData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrameWithMonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UniformizerUnitsInChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace ChartPairDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

noncomputable def radiusIndexEquiv (CD : TiltChart TD ek) :
    Fin CD.zc.n ≃ {l : Fin CD.zc.n // l ∉ CD.P.J} ⊕ {i : Fin TD.r // i ∈ CD.P.I} :=
  (Equiv.sumCompl (fun l => l ∈ CD.P.J)).symm.trans
    ((Equiv.sumCongr CD.P.μ.symm (Equiv.refl _)).trans (Equiv.sumComm _ _))

noncomputable def coordIndexEquiv (CD : TiltChart TD ek) : Fin TD.r ⊕ Fin CD.zc.n ⊕ Fin CD.P.e ≃ Fin CD.D.n :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (radiusIndexEquiv CD) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))).trans
    CD.P.σ.symm

theorem coordEquiv_inl (CD : TiltChart TD ek) (a : Fin TD.r) : coordIndexEquiv CD (Sum.inl a) = CD.P.σ.symm (Sum.inl a) := rfl

theorem coordEquiv_inr_inr (CD : TiltChart TD ek) (k : Fin CD.P.e) :
    coordIndexEquiv CD (Sum.inr (Sum.inr k)) = CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))) := rfl

theorem coordEquiv_inr_inl (CD : TiltChart TD ek) (m : Fin CD.zc.n) : coordIndexEquiv CD (Sum.inr (Sum.inl m)) = CD.radiusCoordIndex m := by
  by_cases h : m ∈ CD.P.J
  · simp [coordIndexEquiv, radiusIndexEquiv, TiltChart.radiusCoordIndex, h, Equiv.sumCompl_symm_apply_of_pos]
  · simp [coordIndexEquiv, radiusIndexEquiv, TiltChart.radiusCoordIndex, h, Equiv.sumCompl_symm_apply_of_neg]

section
variable {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety j KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

noncomputable def enumBaseCoord (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (b : Fin Y.N1) : KY := Y.β (Y.eβ.symm b).1 (Y.eβ.symm b).2

noncomputable def chartPolynomial (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (a : Fin Y.m) : KY :=
  MvPolynomial.aeval (enumBaseCoord Y) (MvPolynomial.map (Y.ib.toRingHom.comp (Y.L a).doubleChart.D.Rb.val.toRingHom) (Y.H a))

variable (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (At : TranslatedCoordinateAtlas Y.FY) (lk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AtlasAgreement Y At) (c : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationChain Y.FY Y.FY.X) (pp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal Y.FY)

noncomputable def chartCoordEquiv (i : At.ι) : Fin At.r ⊕ Fin At.M ⊕ Fin Y.e0 ≃ Fin (Y.L (lk.e i)).doubleChart.D.n :=
  (Equiv.sumCongr (finCongr lk.hr) (Equiv.sumCongr (finCongr (lk.hM.trans (Y.hM (lk.e i)).symm))
    (finCongr (Y.he (lk.e i)).symm))).trans (coordIndexEquiv (Y.L (lk.e i)).doubleChart)

theorem reindex_inl_eq_coord (i : At.ι) (a : Fin At.r) :
    Y.ib ((Y.L (lk.e i)).doubleChart.xbD (chartCoordEquiv Y At lk i (Sum.inl a)) : TD.Kb) = At.X a := by
  show Y.ib ((Y.L (lk.e i)).doubleChart.tiltCoord (Fin.cast lk.hr a)) = At.X a
  rw [(tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (Y.L (lk.e i)).doubleChart).1, lk.hX]

theorem reindex_inr_inl_eq_theta (i : At.ι) (m : Fin At.M) :
    Y.ib ((Y.L (lk.e i)).doubleChart.xbD (chartCoordEquiv Y At lk i (Sum.inr (Sum.inl m))) : TD.Kb) = (At.Y i).θA m := by
  show Y.ib (((Y.L (lk.e i)).doubleChart.xbD (coordIndexEquiv _ (Sum.inr (Sum.inl _)))) : TD.Kb) = (At.Y i).θA _
  rw [coordEquiv_inr_inl, lk.hθA]
  rfl

theorem reindex_inr_inr_eq_omega (i : At.ι) (e : Fin Y.e0) :
    Y.ib ((Y.L (lk.e i)).doubleChart.xbD (chartCoordEquiv Y At lk i (Sum.inr (Sum.inr e))) : TD.Kb) =
      (At.Y i).ω (Fin.cast lk.hE.symm (Fin.castAdd Y.N1 e)) := by
  show Y.ib ((Y.L (lk.e i)).doubleChart.unitCoord (Fin.cast (Y.he (lk.e i)).symm e)) = (At.Y i).ω _
  rw [lk.hω]
  have : Fin.cast lk.hE (Fin.cast lk.hE.symm (Fin.castAdd Y.N1 e)) = Fin.castAdd Y.N1 e := by ext; simp
  rw [this, Y.ωφ]

theorem omega_natAdd_eq_sum (i : At.ι) (b : Fin Y.N1) :
    (At.Y i).ω (Fin.cast lk.hE.symm (Fin.natAdd Y.e0 b)) =
      ∑ b', Y.ib ((Y.G (lk.e i) b b' : (Y.L (lk.e i)).doubleChart.D.Rb) : TD.Kb) * enumBaseCoord Y b' := by
  rw [lk.hω]
  have : Fin.cast lk.hE (Fin.cast lk.hE.symm (Fin.natAdd Y.e0 b)) = Fin.natAdd Y.e0 b := by ext; simp
  rw [this, Y.ωG]
  rfl

theorem exists_mvPolynomial_aeval_eq_denominator (a : Fin Y.m) : ∃ P : MvPolynomial (Fin Y.N1) TD.Kb, (∀ d, P.coeff d ∈ (Y.L a).doubleChart.D.Rb) ∧
    MvPolynomial.aeval (enumBaseCoord Y) (MvPolynomial.map Y.ib.toRingHom P) = chartPolynomial Y a ∧
    ∃ c ∈ (Y.L a).doubleChart.D.Rb, MvPolynomial.constantCoeff P = 1 + ((Y.L a).doubleChart.D.πRb : TD.Kb) * c := by
  obtain ⟨c0, hc0⟩ := Y.H0 a
  refine ⟨MvPolynomial.map (Y.L a).doubleChart.D.Rb.val.toRingHom (Y.H a), fun d => ?_, ?_, (c0 : TD.Kb), c0.2, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (MvPolynomial.coeff d (Y.H a)).2
  · rw [MvPolynomial.map_map]; rfl
  · rw [MvPolynomial.constantCoeff_map, hc0]; simp

noncomputable def productStructure (hπ : ∀ R' ∈ Y.FY.X, Y.FY.π R' =
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Y.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback TD.T.Fb.X TD.T.Fb.π (R'.comap Y.ib))) :
    TiltProductStructure TD (bundledFrame Y.FY c pp) (atlasChartPairData At) Y.ib where
  N1 := Y.N1
  β := enumBaseCoord Y
  indep := Y.indep
  gen := Y.gen
  tiltChart i := (Y.L (lk.e i)).doubleChart.D
  tiltChart_mem i := (Y.L (lk.e i)).doubleChart.mem
  hh i := chartPolynomial Y (lk.e i)
  A_eq i := (lk.hA i).trans (Y.A_eq _)
  hh_pol i := exists_mvPolynomial_aeval_eq_denominator Y (lk.e i)
  cover R hR h1 := by
    obtain ⟨a, ha⟩ := Y.good.2.2.2.1 R hR h1
    exact ⟨lk.e.symm a, by simp only [Equiv.apply_symm_apply]; exact ha⟩
  graded i := ⟨by
    show Y.FY.G.IsGradedSubalgebra (At.Y i).A
    rw [lk.hA i]; exact Y.inv _, by
    obtain ⟨w, hw, hw'⟩ := Y.good.2.1 (lk.e i)
    exact ⟨⟨_, _, w, hw, hw', (Y.L (lk.e i)).doubleChart.g_ne, (Y.L (lk.e i)).doubleChart.hb_ne, (Y.L (lk.e i)).doubleChart.hR,
      (Y.L (lk.e i)).doubleChart.hRb, (Y.L (lk.e i)).doubleChart.hκ⟩, ChartCoordinates.tie_of_mem_charts (Y.L (lk.e i)).doubleChart.mem, (Y.L (lk.e i)).doubleChart.grD, _,
      (Y.L (lk.e i)).doubleChart.hxbD, (Y.L (lk.e i)).doubleChart.hxbW, (Y.L (lk.e i)).doubleChart.pb⟩⟩
  r_eq := lk.hr
  X_eq a := lk.hX a
  T_eq := ⟨Y.γ, fun a => by
    show TD.α a = At.r₀ * Y.γ a
    rw [lk.hr₀]; exact Y.hγ a, lk.hT⟩
  π_eq := hπ
  j_eq := rfl
  G_eq l f hf := Y.FY_G l f hf
  β_wt b := Y.FY_β _ _
  ω_eq i e := rfl
  coord i := ⟨Y.e0, lk.hE, chartCoordEquiv Y At lk i, (Y.L (lk.e i)).doubleChart.xbD, Y.G (lk.e i), (Y.L (lk.e i)).doubleChart.hxbD,
    reindex_inl_eq_coord Y At lk i, reindex_inr_inl_eq_theta Y At lk i, reindex_inr_inr_eq_omega Y At lk i, Y.Gunit _, omega_natAdd_eq_sum Y At lk i⟩
end

end ChartPairDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
