import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TorsorVarValuation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem componentLabel_of_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    L.doubleChart.P.componentLabel k = Sum.inl (L.doubleChart.P.μ ⟨k, hk⟩) := by
  rw [ProductDoubleChartOverData.componentLabel, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hk]; rfl

theorem componentLabel_of_not_mem (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin TD.r) (hk : k ∉ L.doubleChart.P.I) :
    L.doubleChart.P.componentLabel k = Sum.inr (Fintype.equivFin {i // i ∉ L.doubleChart.P.I} ⟨k, hk⟩) := by
  rw [ProductDoubleChartOverData.componentLabel, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hk]; rfl

theorem cast_mem_matchedCoords (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {i : Fin L.tauData.c.n} (hi : i ∈ L.tauData.c.C.xs) :
    Fin.cast L.hn i ∈ L.doubleChart.P.J := by
  rw [L.hJ]; exact (L.hxs i).mp hi

noncomputable def logCoordValue (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (φ : C →+* O) (x : Fin TD.r → C)
    (i : Fin L.tauData.c.n) : O :=
  if hi : i ∈ L.tauData.c.C.xs then φ (x (L.doubleChart.P.μ.symm ⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩).1) else 1

noncomputable def unmatchedCoordValue (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (φ : C →+* O) (x : Fin TD.r → C)
    (e : Fin L.doubleChart.P.numUnmatched) : O :=
  φ (x ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).1)

section
variable (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (pr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
  (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hpr : IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr) (htr : L.IsChartTransport ε)
include hpr htr

theorem equiv_proj_ofChartRing_eq (s' : L.tauData.c.S) :
    ε (pr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := L.doubleChart.P.numUnmatched) L.tauData.c.C s')) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s') := by
  rw [hpr.1, htr.1]

theorem torsorVar_inl_coord_xi_correspond {C : Type u} [CommRing C] (φ : C →+* O) (x : Fin TD.r → C) (i : Fin L.tauData.c.n)
    (hi : i ∈ L.tauData.c.C.xs) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) (h : (L.doubleChart.P.μ ⟨k, hk⟩).1 = Fin.cast L.hn i) :
    ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inl i))) = torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel k) ∧
    L.eS.symm (L.doubleChart.zc.C.coord (L.doubleChart.P.μ ⟨k, hk⟩).1) = L.tauData.c.C.coord i ∧ logCoordValue L φ x i = φ (x k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hpr.2.1 i hi, htr.2.1 i hi (cast_mem_matchedCoords L hi), componentLabel_of_mem L k hk,
      show (⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩ : ↥L.doubleChart.P.J) = L.doubleChart.P.μ ⟨k, hk⟩ from Subtype.ext h.symm]
  · rw [L.eS.symm_apply_eq, L.ht, h]
  · have e : L.doubleChart.P.μ.symm ⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩ = ⟨k, hk⟩ := by
      rw [Equiv.symm_apply_eq]; exact Subtype.ext h.symm
    rw [logCoordValue, dif_pos hi, e]

theorem equiv_proj_torsorVar_inr_eq (e : Fin L.doubleChart.P.numUnmatched) :
    ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inr e))) =
      torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).1) := by
  rw [hpr.2.2.1, htr.2.2, componentLabel_of_not_mem L _ ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).2]
  simp
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts
