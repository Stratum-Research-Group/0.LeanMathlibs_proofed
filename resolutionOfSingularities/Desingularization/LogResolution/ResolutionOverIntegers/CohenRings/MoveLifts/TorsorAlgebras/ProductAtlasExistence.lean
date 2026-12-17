import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductCoordinateChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartDimension
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ProductCoordinates

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem productAtlasExistsOfIngredients (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : ProductAtlasExistsOfIngredients Vp Λ kb := by
  intro hF hGE hTau hPte hPkg hHP hFr hCo hDim hZR red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ γ hN hAC
    hRed hek hFVX hFVG hFVπ hFVp hF0p hM hγ m L hgood hbase r M'' hrho
  classical
  have hm : 0 < m := hgood.2.2.2.2
  obtain ⟨_, _, e, s, φ, hB⟩ := id hM
  have hdim : ∀ a a', (L a).doubleChart.zc.n = (L a').doubleChart.zc.n ∧ (L a).doubleChart.P.e = (L a').doubleChart.P.e := fun a a' =>
    hDim red t FV TD ek hM hFVp hek hZR (L a).doubleChart (L a').doubleChart
  have hcB : ∀ a, (L a).tauData.cB.n = mt + 1 + (Algebra.trdeg Λ K₀).toNat + e := fun a => by
    obtain ⟨RB, hRB, h1⟩ := hbase a
    have hX := (L a).tauData.cB.sub hRB
    exact dim_eq_add_trdeg_of_boundaryIdeal hB hZR (L a).tauData.cB hRB h1 (by have h := F₀.pπ RB hX; rwa [F₀.pe] at h) (F₀.algebraMap_mem_boundaryIdeal RB hX)
  let a0 : Fin m := ⟨0, hm⟩
  have hnB : ∀ a, (L a).tauData.cB.n = (L a0).tauData.cB.n := fun a => (hcB a).trans (hcB a0).symm
  have hMa : ∀ a, (L a).doubleChart.zc.n = (L a0).doubleChart.zc.n := fun a => (hdim a a0).1
  have hea : ∀ a, (L a).doubleChart.P.e = (L a0).doubleChart.P.e := fun a => (hdim a a0).2
  let N1 := Fintype.card (Σ a : Fin m, Fin (L a).tauData.cB.n)
  let eβ : (Σ a : Fin m, Fin (L a).tauData.cB.n) ≃ Fin N1 := Fintype.equivFin _
  obtain ⟨KY, fKY, aKY, ib, β', hind, hgen⟩ := hF kb TD.Kb N1
  choose wa hwa using hgood.2.1
  have hXc : ∀ a k, (L a).doubleChart.tiltCoord k = TD.tiltCoord k := fun a => (hCo red t FV TD ek (L a).doubleChart).1
  have hunit : ∀ a, ∃ x : (L a).doubleChart.D.Rb, IsUnit x ∧ r a a = x • (1 : Matrix _ _ (L a).doubleChart.D.Rb) := fun a =>
    ⟨⟨_, tiltDenominator_mem_tiltAffineRing (L a).doubleChart⟩ ^ M'', (isUnit_of_coe_eq_tiltDenominator (L a).doubleChart _ rfl).pow _, hrho.1 a _ rfl⟩
  obtain ⟨bix0, G, hinj, hGa⟩ := hGE m ((L a0).tauData.cB.n) N1 (fun a => (L a).tauData.cB.n) hnB eβ
    (fun a => (L a).doubleChart.D.Rb) r hm hunit
  choose τ hτ using fun a => hTau red t FV TD ek F₀ N X' V (L a)
  let wβ : Fin N1 → Fin (l + TD.r) → ℤ := fun b => -(M'' • wa (eβ.symm b).1)
  have hrw := fun a => rows_mem_component L hnB eβ r M'' hrho.2.1 wa (fun a => (hwa a).2) bix0 G (fun a => (hGa a).2.1)
    (fun a => (hGa a).2.2) a
  have hpk : ∀ a, Nonempty (ProductChartData (L a) ib β' wβ (G a) (fun i => bix0 (Fin.cast (hnB a) i)) (τ a)) := fun a =>
    hPkg red t FV TD ek F₀ N X' V (L a) KY ib N1 β' wβ (G a) _ (τ a) hN hek hFVp hFVG hM hind hgen (hgood.1 a)
      ⟨wa a, hwa a⟩ (hτ a).1 (hτ a).2.1 (hτ a).2.2.1 (hτ a).2.2.2.1 (hτ a).2.2.2.2 (hGa a).1 (hrw a).1 (hrw a).2
  let pk := fun a => (hpk a).some
  obtain ⟨FY, hFX, hFG, hFβ, hFπ, hFc⟩ := hFr red t FV TD ek m (fun a => (L a).doubleChart) KY ib N1 β' wβ
    (fun a => (pk a).H) (fun a => (pk a).A) hm hind hgen (fun a => (pk a).Hne) (fun a => (pk a).Hwt)
    (fun a => (pk a).A_eq)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hXw, -⟩ := TD.clauses
  have hω' : ∀ a, (L a).doubleChart.P.e + N1 = (L a0).doubleChart.P.e + N1 := fun a => by rw [hea a]
  have hβ' : ∀ b, β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩) = β' b := fun b => by simp
  have hfun : (fun b => β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩)) = β' := funext hβ'
  have hset : ∀ a, {y | ∃ b, ∃ x : (pk a).A, (x : KY) = (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm b) ∧
      y = Ideal.Quotient.mk (Ideal.span {(pk a).πA}) x} =
      {y | ∃ b, ∃ x : (pk a).A, (x : KY) = (L a).productCoord ib β' (G a) b ∧
      y = Ideal.Quotient.mk (Ideal.span {(pk a).πA}) x} := fun a =>
    Set.ext fun y => ⟨fun ⟨b, x, h1, h2⟩ => ⟨_, x, h1, h2⟩, fun ⟨b, x, h1, h2⟩ => ⟨Fin.cast (hω' a) b, x, by simp [h1], h2⟩⟩
  have hθ : ∀ a (k : Fin (L a).doubleChart.zc.n), ∃ g, ib ((L a).doubleChart.radiusCoord k) ∈ FY.G.pc g := fun a k => by
    obtain ⟨g, hg⟩ := (hCo red t FV TD ek (L a).doubleChart).2.2.2.2 ((L a).doubleChart.radiusCoordIndex k)
    exact ⟨g, hFG _ _ hg⟩
  have hφ : ∀ a k, ∃ g, (L a).doubleChart.unitCoord k ∈ TD.T.Fb.G.pc g := fun a k =>
    (hCo red t FV TD ek (L a).doubleChart).2.2.2.2 _
  have hindY : AlgebraicIndependent ib.fieldRange (fun b => β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩)) := by
    rw [hfun]; exact hind
  have hgenY : IntermediateField.adjoin kb (Set.range ib ∪ Set.range (fun b => β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩))) = ⊤ := by
    rw [hfun]; exact hgen
  have hAeq : ∀ a, (pk a).A = productChart ib (fun b => β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩)) (L a).doubleChart.D.Rb
      (MvPolynomial.aeval (fun b => β' (eβ ⟨(eβ.symm b).1, (eβ.symm b).2⟩))
        (MvPolynomial.map (ib.toRingHom.comp (L a).doubleChart.D.Rb.val.toRingHom) (pk a).H)) := fun a => by
    rw [hfun]; exact (pk a).A_eq
  have hωG : ∀ a b, (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm (Fin.natAdd (L a0).doubleChart.P.e b)) =
      ∑ b', ib (G a b b' : TD.Kb) * β' (eβ ⟨(eβ.symm b').1, (eβ.symm b').2⟩) := fun a b => by
    rw [productCoord_natAdd (L a) ib β' (G a) (hea a) (hω' a) b]; simp only [hβ']
  have hωb : ∀ a c, (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm (Fin.natAdd (L a0).doubleChart.P.e (bix0 c))) =
      ((pk a).bY (Fin.cast (hnB a).symm c) : KY) := fun a c => by
    rw [productCoord_natAdd (L a) ib β' (G a) (hea a) (hω' a), (pk a).hbY]; simp
  have hhomA : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous FY.G (⟨(L a0).doubleChart.zc.n, (L a0).doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k),
      fun i => ib ((L a).doubleChart.radiusCoord (Fin.cast (hMa a).symm i)),
      fun j => (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm j)⟩ : MixedCoordinates KY TD.r) := fun a x => by
    rcases x with k | i | j
    · exact ⟨_, hFG _ _ (hXw k).2⟩
    · exact hθ a _
    · exact exists_productCoord_mem_component (L a) ib β' wβ FY.G hFG hFβ (hφ a) (G a) (hrw a).1 _
  have hhomB : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous FY.G (⟨(L a0).doubleChart.zc.n, (L a0).doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k),
      fun i => ((pk a).θB (Fin.cast (hMa a).symm i) : KY),
      fun j => (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm j)⟩ : MixedCoordinates KY TD.r) := fun a x => by
    rcases x with k | i | j
    · exact ⟨_, hFG _ _ (hXw k).2⟩
    · exact exists_baseCoord_mem_component (L a) ib β' wβ (pk a) FY.G hFG hFβ hind _
    · exact exists_productCoord_mem_component (L a) ib β' wβ FY.G hFG hFβ (hφ a) (G a) (hrw a).1 _
  have hlc : ∀ a (f : (pk a).A ⧸ Ideal.span {(pk a).πA}), ∃ v w, IsUnit w ∧ f * w = v ∧
      v ∈ Algebra.adjoin kb (Set.range (pk a).s ∪ {y | ∃ b, ∃ x : (pk a).A,
        (x : KY) = (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm b) ∧ y = Ideal.Quotient.mk _ x}) ∧
      w ∈ Algebra.adjoin kb (Set.range (pk a).s ∪ {y | ∃ b, ∃ x : (pk a).A,
        (x : KY) = (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm b) ∧ y = Ideal.Quotient.mk _ x}) :=
    fun a f => by rw [hset a]; exact (pk a).lc1 f
  refine ⟨KY, fKY, aKY,
    { m := m, L := L, r := r, M'' := M'', rho := hrho, ib := ib, β := fun a c => β' (eβ ⟨a, c⟩),
      A := fun a => (pk a).A, chart := fun a => (hFc a).1, hRb := fun a => (pk a).hRb,
      hβ := fun a' a c => var_mem (pk a') _,
      XA := fun a k => ⟨ib (TD.tiltCoord k), map_tiltCoord_mem (pk a) (hXc a) k⟩, hXA := fun a k => rfl,
      πA := fun a => (pk a).πA, hπA := fun a => ⟨(pk a).hπA, chartUniformizer_eq_prod_pow (pk a) (hXc a)⟩,
      hprime := fun a => prime_or_isUnit_map_tiltCoord_of_mem_spec (pk a) hHP hind,
      bY := fun a => (pk a).bY,
      hbY := fun a' i => ((pk a').hbY i).trans (sum_row_mul_eq_sum_sigma L hnB eβ r bix0 G (fun a => (hGa a).2.1) ib β' a' i),
      sE := fun a => (pk a).s, tE := fun a => (pk a).sb.comp (τ a).tau, hsE := fun a => (pk a).hs,
      pte := fun hAC' a => satisfiesChartConditions_of_tiltCoord_eq (pk a) (hXc a) hPte hAC' (hτ a).1 (hgood.2.2.1 a),
      good := hgood, γ := γ, hγ := hγ, M := (L a0).doubleChart.zc.n, e0 := (L a0).doubleChart.P.e, N1 := N1,
      nB := (L a0).tauData.cB.n, hM := hMa, he := hea, hnB := hnB, τ := τ, isTau := fun a => (hτ a).1,
      t0 := fun a => (hτ a).2.1, add := fun a => (hτ a).2.2.1, expansion_fixes_monomialCoord := fun a => (hτ a).2.2.2.1, expansion_fixes_residueField := fun a => (hτ a).2.2.2.2,
      sb := fun a => (pk a).sb, sb' := fun a => (pk a).sb', sb_s := fun a => (pk a).sb_s,
      sb_b := fun a => (pk a).sb_b, sb_t := fun a => rfl, sb'_t := fun a => (pk a).sb'_t,
      sb'_b := fun a => (pk a).sb'_b, eβ := eβ,
      indep := hindY,
      gen := hgenY,
      H := fun a => (pk a).H,
      A_eq := hAeq,
      H0 := fun a => (pk a).H0,
      θB := fun a i => ((pk a).θB (Fin.cast (hMa a).symm i) : KY),
      hθB := fun a i => ⟨_, rfl, (pk a).hθB _⟩,
      ω := fun a j => (L a).productCoord ib β' (G a) (Fin.cast (hω' a).symm j),
      ωφ := fun a k => productCoord_castAdd (L a) ib β' (G a) (hea a) (hω' a) k,
      G := G, Gunit := fun a => (hGa a).1,
      ωG := hωG,
      bix := fun c => Fin.natAdd _ (bix0 c),
      bix_inj := fun c c' h => hinj ((Fin.natAdd_inj _).1 h),
      ωb := hωb,
      FY := FY, FY_X := hFX, FY_G := hFG, FY_β := fun a c => ⟨_, hFβ _⟩, FY_π := hFπ,
      inv := fun a => (hFc a).2,
      sepA := fun a => mixedCoordinates_mk_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis kb) (hMa a) (hω' a) (fun k => ib (TD.tiltCoord k)) (fun i => ib ((L a).doubleChart.radiusCoord i)) ((L a).productCoord ib β' (G a)) (pk a).sepA,
      sepB := fun a => mixedCoordinates_mk_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis kb) (hMa a) (hω' a) (fun k => ib (TD.tiltCoord k)) (fun i => ((pk a).θB i : KY)) ((L a).productCoord ib β' (G a)) (pk a).sepB,
      etA := fun a => mixedCoordinates_mk_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (pk a).A) (hMa a) (hω' a) (fun k => ib (TD.tiltCoord k)) (fun i => ib ((L a).doubleChart.radiusCoord i)) ((L a).productCoord ib β' (G a)) (pk a).etA,
      etB := fun a => mixedCoordinates_mk_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (pk a).A) (hMa a) (hω' a) (fun k => ib (TD.tiltCoord k)) (fun i => ((pk a).θB i : KY)) ((L a).productCoord ib β' (G a)) (pk a).etB,
      homA := hhomA, homB := hhomB,
      lc1 := hlc }, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
