import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.WeightSubgroup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartResidueMapGraded
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedTranslation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TiltChartGrading

def extendWeightAddMonoidHom (jj r : ℕ) : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ) where
  toFun := extendWeight jj r
  map_zero' := by funext l'; simp [extendWeight]
  map_add' a b := by funext l'; simp only [extendWeight, Pi.add_apply]; split_ifs <;> simp

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

noncomputable def lambdaWeight (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (x : {i // i ∈ L.doubleChart.P.I}) : Fin (l + TD.r) → ℤ :=
  torusWeight l TD.r x.1 - extendWeight l TD.r (Classical.choose (L.doubleChart.P.hlam x.1 x.2).2.2)

noncomputable def variableWeight (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : ↥L.doubleChart.P.J ⊕ Fin L.doubleChart.P.numUnmatched → (Fin (l + TD.r) → ℤ) :=
  Sum.elim (fun j => lambdaWeight L (L.doubleChart.P.μ.symm j))
    (fun e => torusWeight l TD.r ((Fintype.equivFin {i : Fin TD.r // i ∉ L.doubleChart.P.I}).symm e).1)

def variableEquiv (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : ↥L.tauData.c.C.xs ⊕ Fin L.doubleChart.P.numUnmatched ≃ ↥L.doubleChart.P.J ⊕ Fin L.doubleChart.P.numUnmatched :=
  Equiv.sumCongr (Equiv.subtypeEquiv (finCongr L.hn) (fun i => by rw [L.hJ]; exact L.hxs i)) (Equiv.refl _)

noncomputable def extendedVariableWeight (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Fin L.tauData.c.n ⊕ Fin L.doubleChart.P.numUnmatched → (Fin (l + TD.r) → ℤ) :=
  Sum.elim (fun i => if h : i ∈ L.tauData.c.C.xs then variableWeight L (variableEquiv L (Sum.inl ⟨i, h⟩)) else 0)
    (fun e => variableWeight L (variableEquiv L (Sum.inr e)))

theorem isGradingBySubsets_tiltChartPiece (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsGradingBySubsets (tiltChartPiece L) := by
  refine ⟨?_, fun _ => ?_, fun a b x y hx hy => ?_, fun a x y hx hy => ?_⟩ <;>
    simp only [tiltChartPiece, Set.mem_ofPred_eq] at *
  · rw [OneMemClass.coe_one]; exact TD.T.Fb.G.one
  · rw [ZeroMemClass.coe_zero]; exact zero_mem _
  · rw [MulMemClass.coe_mul]; exact TD.T.Fb.G.mul _ _ _ _ hx hy
  · rw [AddMemClass.coe_add]; exact add_mem hx hy

theorem map_torsorVar_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hTr : L.IsChartTransport ε) :
    ∀ v, ε.toRingHom (torsorVar p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched v) = torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (variableEquiv L v) := by
  rintro (⟨i, hi⟩ | e)
  · exact hTr.2.1 i hi _
  · exact hTr.2.2 e

theorem exists_mem_tiltChartPiece_quotient_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (hG : FV.G = X'.F.G)
    (hghb : ∃ w, (L.doubleChart.g : TD.Kh) ∈ TD.T.F.G.pc w ∧ (L.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w)
    (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hTr : L.IsChartTransport ε) (w : Fin (l + TD.r) → ℤ)
    (y : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
    (hy : y ∈ weightSubgroup p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L) w) :
    ∃ xb ∈ tiltChartPiece L w, L.doubleChart.q (ε y) = Ideal.Quotient.mk _ xb := by
  have hL := map_torsorVar_eq L ε hTr
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.chartResidueMapIsGraded Vp Λ kb red t FV TD ek L.doubleChart (fun a => (L.tauData.𝒢.𝒜 a).map L.eS.toAddMonoidHom)
    (extendWeightAddMonoidHom l TD.r) (variableWeight L) (fun _ => rfl) ?_ ?_ ?_ hghb w (ε y)
    (map_mem_weightSubgroup p L.tauData.c.C L.doubleChart.zc.C L.tauData.c.C.xs L.doubleChart.P.J L.eS ε.toRingHom (variableEquiv L) (fun s => hTr.1 s) hL L.tauData.𝒢.𝒜
      (extendWeightAddMonoidHom l TD.r) (variableWeight L) w y hy)
  · rintro a s ⟨s0, hs0, rfl⟩
    obtain ⟨a0, ha0, y, hy⟩ := L.tauData.hσ.2 a s0 hs0 1
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L a0, hG ▸ ha0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_toZariskiChart_eq L (y := y)
      (by rw [map_sub, ← pow_one L.tauData.c.C.monomial, ← hy, sub_sub_cancel])).symm⟩
  · intro i hi
    show _ ∈ TD.T.F.G.pc (lambdaWeight L (L.doubleChart.P.μ.symm (L.doubleChart.P.μ ⟨i, hi⟩)))
    rw [Equiv.symm_apply_apply]
    exact (Classical.choose_spec (L.doubleChart.P.hlam i hi).2.2).2
  · intro i hi
    show torusWeight l TD.r ((Fintype.equivFin {i : Fin TD.r // i ∉ L.doubleChart.P.I}).symm (Fintype.equivFin _ ⟨i, hi⟩)).1 = _
    rw [Equiv.symm_apply_apply]

theorem exists_theta_mem_image_weightSubgroup (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hTr : L.IsChartTransport ε)
    (i : Fin L.doubleChart.zc.n) : ∃ w, torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i ∈
      ε '' (weightSubgroup p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L) w : Set _) := by
  have hL := map_torsorVar_eq L ε hTr
  have := LocalTranslationGrading.gradedMonoid_of_gradedRing_quotient_pow L.tauData.𝒢.𝒜 L.tauData.c.C.completionIdeal L.tauData.𝒢.graded L.tauData.𝒢.closed
  unfold torsorRadiusCoord
  split_ifs with hi
  · have hm := torsorVar_mem_weightSubgroup p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L)
      (SetLike.one_mem_graded L.tauData.𝒢.𝒜) ((variableEquiv L).symm (Sum.inl ⟨i, hi⟩))
    refine ⟨_, _, hm, ?_⟩
    show ε.toRingHom _ = _
    rw [hL, Equiv.apply_symm_apply]
  · have hm := ofChartRing_mem_weightSubgroup p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L) _ _
      (L.tauData.𝒢.ht (Fin.cast L.hn.symm i))
    refine ⟨_, _, hm, ?_⟩
    rw [hTr.1, L.ht]
    simp

end

end TiltChartGrading

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
