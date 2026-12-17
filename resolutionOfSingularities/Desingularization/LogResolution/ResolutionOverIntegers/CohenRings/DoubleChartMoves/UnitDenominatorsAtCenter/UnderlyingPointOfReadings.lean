import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltEmbeddingToChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartReadings

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} [CharP kb p] [FaithfulSMul Λ K₀] [FaithfulSMul Λ KV]
  {KY : Type u} [Field KY] [Algebra kb KY]

theorem coe_tiltUniformizer_eq_prod_tiltCoord_pow (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) :
    (((G.L a).doubleChart.D.πRb : TD.Kb)) = ∏ k, TD.tiltCoord k ^ TD.α k := by
  apply (G.ib : TD.Kb →+* KY).injective
  have h2 : ((G.πA a : G.A a) : KY) = ∏ k, G.ib (TD.tiltCoord k) ^ TD.α k := by
    rw [(G.hπA a).2]; simp [G.hXA]
  have h3 : G.ib ((G.L a).doubleChart.D.πRb : TD.Kb) = G.ib (∏ k, TD.tiltCoord k ^ TD.α k) := by
    rw [← (G.hπA a).1, h2]; simp [map_prod, map_pow]
  exact h3

theorem existsCommonLiftOnOverlaps_of_readings (hU1 : ExistsTiltPointOfPoint.{u}) (hU2 : ExistsUntiltPointOfTiltPoint.{u}) (hU3 : ExistsCorrespondingLiftOnSecondChart.{u}) (hU8 : ExistsRestriction.{u})
    (hTube : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.RestrictionMemTube Vp Λ kb) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsChartRing Vp Λ kb) (hLam : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsUnitPart Vp Λ kb)
    (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.StandingGeometricHypotheses Vp red t FV F₀ N X' V) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) : G.ExistsCommonLiftOnOverlaps := by
  intro i i' R hi hi' _ _ φ hφ0 hφ1
  obtain ⟨hB, -, hFX, -, -, -, -, -, -, hAC, -, hstd⟩ := id hG
  let ψ : G.A i →+* O := φ.comp (Subalgebra.inclusion hi).toRingHom
  let ψ' : G.A i' →+* O := φ.comp (Subalgebra.inclusion hi').toRingHom
  have hπR : (⟨G.πA i', hi' (G.πA i').2⟩ : R) = ⟨G.πA i, hi (G.πA i).2⟩ := Subtype.ext (by
    show ((G.πA i' : G.A i') : KY) = ((G.πA i : G.A i) : KY)
    rw [(G.hπA i').1, (G.hπA i).1, coe_tiltUniformizer_eq_prod_tiltCoord_pow G i', coe_tiltUniformizer_eq_prod_tiltCoord_pow G i])
  have e1 : compTiltEmbedding G i ψ (G.L i).doubleChart.D.πRb = φ ⟨G.πA i, hi (G.πA i).2⟩ := tiltChartHom_tiltUniformizer G i ψ
  have e2 : compTiltEmbedding G i' ψ' (G.L i').doubleChart.D.πRb = φ ⟨G.πA i, hi (G.πA i).2⟩ := by
    rw [tiltChartHom_tiltUniformizer G i' ψ', ← hπR]; rfl
  have h0 : compTiltEmbedding G i ψ (G.L i).doubleChart.D.πRb ≠ 0 := by rw [e1]; exact hφ0
  have h1 : Vp.v (compTiltEmbedding G i ψ (G.L i).doubleChart.D.πRb) < 1 := by rw [e1]; exact hφ1
  have h0' : compTiltEmbedding G i' ψ' (G.L i').doubleChart.D.πRb ≠ 0 := by rw [e2]; exact hφ0
  have h1' : Vp.v (compTiltEmbedding G i' ψ' (G.L i').doubleChart.D.πRb) < 1 := by rw [e2]; exact hφ1
  obtain ⟨τ, hτ, hτt, -⟩ := hU1 p O Vp Λ TD.Kh kb TD.Kb (G.L i).doubleChart.D (compTiltEmbedding G i ψ) h0 h1
  obtain ⟨τ', hτ', -, -⟩ := hU1 p O Vp Λ TD.Kh kb TD.Kb (G.L i').doubleChart.D (compTiltEmbedding G i' ψ') h0' h1'
  obtain ⟨Ph, j, hPj, hC⟩ := hU2 p O Vp Λ TD.Kh kb TD.Kb red t hB hAC (G.L i).doubleChart.D τ hτt
  have hag : ∀ (x : (G.L i).doubleChart.D.Rb) (x' : (G.L i').doubleChart.D.Rb), (x : TD.Kb) = (x' : TD.Kb) →
      compTiltEmbedding G i ψ x = compTiltEmbedding G i' ψ' x' := by
    intro x x' h
    show φ ⟨G.ib (x : TD.Kb), _⟩ = φ ⟨G.ib (x' : TD.Kb), _⟩
    congr 1; exact Subtype.ext (by simp only [h])
  obtain ⟨j', hPj', hC'⟩ := hU3 p O Vp Λ kb red t KV l FV TD ek (G.L i).doubleChart (G.L i').doubleChart (compTiltEmbedding G i ψ) (compTiltEmbedding G i' ψ')
    hAC hB (coe_tiltUniformizer_eq_prod_tiltCoord_pow G i) (coe_tiltUniformizer_eq_prod_tiltCoord_pow G i') hag h0 h1 τ Ph j hτ hPj hC τ' hτ'
  obtain ⟨P, hRt, hPR, hA, hA'⟩ := hU8 p O Vp Λ kb red t KV l FV TD ek (G.L i).doubleChart (G.L i').doubleChart Ph j j' hPj hPj'
  have hPV : P.R ∈ V := hFX ▸ hPR
  have prem : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadingHypotheses (G.L i) (compTiltEmbedding G i ψ) τ Ph j P :=
    ⟨hG, coe_tiltUniformizer_eq_prod_tiltCoord_pow G i, h0, h1, hτ, hPj, hC, hRt, hPV, hA⟩
  have prem' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadingHypotheses (G.L i') (compTiltEmbedding G i' ψ') τ' Ph j' P :=
    ⟨hG, coe_tiltUniformizer_eq_prod_tiltCoord_pow G i', h0', h1', hτ', hPj', hC', hRt, hPV, hA'⟩
  obtain ⟨hPt, Rc, hRcV, hcen, hRc⟩ := hTube red t FV TD ek F₀ N X' V (G.L i) _ τ Ph j P prem
  obtain ⟨-, Rc', hRcV', hcen', hRc'⟩ := hTube red t FV TD ek F₀ N X' V (G.L i') _ τ' Ph j' P prem'
  obtain ⟨jV, τV, hChartLift, hTV⟩ := ReductionModUniformizer.exists_isChartLift_teichmuller_of_mem_spec hAC hstd (G.L i).tauData.c hPt hRcV hcen hRc
  obtain ⟨jV', τV', hLV', hTV'⟩ := ReductionModUniformizer.exists_isChartLift_teichmuller_of_mem_spec hAC hstd (G.L i').tauData.c hPt hRcV' hcen' hRc'
  obtain ⟨hn, hr⟩ := readsChartRingAt_and_readsUnitPartAt G i ψ P jV τV hChartLift hTV (hS red t FV TD ek F₀ N X' V (G.L i) _ τ Ph j P prem)
    (hLam red t FV TD ek F₀ N X' V (G.L i) _ τ Ph j P prem)
  obtain ⟨-, hr'⟩ := readsChartRingAt_and_readsUnitPartAt G i' ψ' P jV' τV' hLV' hTV' (hS red t FV TD ek F₀ N X' V (G.L i') _ τ' Ph j' P prem')
    (hLam red t FV TD ek F₀ N X' V (G.L i') _ τ' Ph j' P prem')
  exact ⟨P, jV, τV, jV', τV', hPt, hChartLift, hLV', hn, hr, hr'⟩

theorem underlyingPointExistsOfReadings (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.UnderlyingPointExistsOfReadings Vp Λ kb := by
  intro h1 h2 h3 h8 h4 h5 h6 red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G hB hsc hFX hFG hFπ hFp hN
    hF0p hbase hloc hAC hsemi hstd
  exact existsCommonLiftOnOverlaps_of_readings h1 h2 h3 h8 h4 h5 h6
    ⟨hB, hsc, hFX, hFG, hFπ, hFp, hN, hF0p, hbase, hAC, hsemi, hstd⟩ G

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartReadings
