import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltEmbeddingMonomials
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

noncomputable def atlas [Desingularization.LogResolution.FFiniteCharPos kb] (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hek : TiltChartCoordinatesCompatible Vp Λ kb)
    (hr : 0 < r₀) (hFT : ∀ a, (residueFieldToTorsorAlgebraOfChart p ek (Y.L a).doubleChart.kap (Y.L a).doubleChart.P.J (Y.L a).doubleChart.P.numUnmatched).FiniteType)
    (hOA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsOverlapLocalization.{u} p) (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.CompatibleCompRingHom.{u} p) (hPowerSeriesLifting : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.PowerSeriesMapExtendsToLocalization.{u})
    (hsE : Y.toLinkedChartGeometry.CompatibleOnOverlaps Y.sE) (htE : Y.toLinkedChartGeometry.CompatibleOnOverlaps Y.tE) : TranslatedCoordinateAtlas Y.FY where
  tor := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties.torusPresentation Y.FY.G
  isTor := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties.isTorusPresentation_torusPresentation Y.FY.G
  r := TD.r
  X k := Y.ib (TD.tiltCoord k)
  T := monomial Y
  r₀ := r₀
  M := Y.M
  E := Y.e0 + Y.N1
  nB := Y.nB
  ι := Fin Y.m
  fin := inferInstance
  Y a := chart hek Y a hr (hFT a)
  chart a := ⟨Y.chart a, fun R hR => by rw [Y.FY_X]; exact Set.mem_iUnion.2 ⟨a, hR⟩⟩
  cover R hR := by
    rw [Y.FY_X] at hR
    exact Set.mem_iUnion.1 hR
  sep a := ⟨Y.sepA a, Y.sepB a⟩
  etale a := ⟨Y.etA a, Y.etB a⟩
  T_ne := monomial_ne_zero Y
  T_X := by
    rw [monomial_eq_prod_tiltEmbedding_pow]
    exact prod_mem fun k _ => pow_mem (Subfield.subset_closure (Set.mem_range_self (f := fun k => Y.ib (TD.tiltCoord k)) k)) _
  r₀_pos := hr
  π_eq R hR := by
    rw [Y.FY_π R hR, ← monomial_pow_eq_tiltEmbedding_prod]
    exact ⟨Submodule.subset_span (Set.mem_singleton _), fun _ h => h⟩
  hom a := ⟨Y.homA a, Y.homB a⟩
  T_hom := ⟨_, Y.FY_G _ _ (prod_pow_mem_piece_sum_smul TD.T.Fb.G TD.tiltCoord _ tiltCoord_mem_piece_torusWeight Y.γ)⟩
  X_wt := ⟨fun i => torusWeight l TD.r i, fun i' => Fin.natAdd l i', fun i => Y.FY_G _ _ (tiltCoord_mem_piece_torusWeight i), fun i i' => by
    simp only [torusWeight, Fin.val_natAdd, Nat.add_left_cancel_iff, Fin.val_inj, eq_comm]⟩
  X_unit R hR hu i := isUnitIn_tiltEmbedding_tiltCoord_of_isUnitIn_monomial Y R hR hu i
  t0 a := monomialChart_isIdentityOnZeroSection hek Y a hr (hFT a)
  add a := monomialChart_isAdditive hek Y a hr (hFT a)
  translation_fixes_monomialCoords a := monomialChart_fixesCoord hek Y a hr (hFT a)
  lc1 a := monomialChart_residuallyGenerated hek Y a hr (hFT a)
  inv a := monomialChart_exists_inverseSection hek Y a hr (hFT a)
  ovlA i j _ R hR hT := exists_formallyUnramified_overlap_of_mem_spec_inter Y hr hOA hCM Y.sE hsE _ (valuesAt_sourceHom Y hek) i j R hR hT
  ovlB i j _ R hR hT := exists_formallyUnramified_overlap_of_mem_spec_inter Y hr hOA hCM Y.tE htE Y.θB (valuesAt_targetHom Y hek) i j R hR hT
  addX i j _ R hR hT P hP := exists_formallyUnramified_powerSeries_lift_of_mem_spec_inter Y hr hek hPowerSeriesLifting hOA hCM hFT htE i j R hR hT P hP

end ChartAtlas

theorem existsTranslatedCoordinateAtlas_of_tiltChartCoordinatesCompatible {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hek : TiltChartCoordinatesCompatible Vp Λ kb) : ChartGluingConditions.ExistsTranslatedCoordinateAtlas Vp Λ kb := by
  intro hOA hCM hPowerSeriesLifting red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y _ _ hr _ hsE htE
  exact ⟨ChartAtlas.atlas Y hek hr (fun a => ChartAtlas.finiteType_residueFieldToTorsorAlgebraOfChart (Y.L a).doubleChart) hOA hCM hPowerSeriesLifting hsE htE,
    ⟨{ e := Equiv.refl _, hr := rfl, hM := rfl, hE := rfl, hr₀ := rfl, hT := rfl, hX := fun _ => rfl,
       hA := fun _ => rfl, hθA := fun _ _ => rfl, hθB := fun _ _ => rfl, hω := fun _ _ => rfl }⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
