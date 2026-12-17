import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TwoVariableMixedCoords
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace EtaleSeparableCoordinates

theorem isPBasisRing_comp_equiv {A : Type*} [CommRing A] {q d d' : ℕ} {t : Fin d → A} (e : Fin d' ≃ Fin d)
    (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing q t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing q (fun i => t (e i)) := by
  classical
  let E : (Fin d' → Fin q) ≃ (Fin d → Fin q) := e.arrowCongr (Equiv.refl _)
  have hm : ∀ β : Fin d' → Fin q,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (p := q) (fun i => t (e i)) β = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (p := q) t (E β) := by
    intro β
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, E, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    exact Fintype.prod_equiv e _ _ (fun i => by simp)
  intro a
  obtain ⟨c, hc, hu⟩ := ht a
  refine ⟨fun β => c (E β), ?_, ?_⟩
  · simp only [hm]
    rw [hc]
    exact (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
  · intro c' hc'
    have h1 : a = ∑ α, (c' (E.symm α)) ^ q * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (p := q) t α := by
      rw [hc']
      simp only [hm]
      exact Fintype.sum_equiv E _ _ (fun β => by simp)
    have h2 := hu _ h1
    funext β
    have := congrFun h2 (E β)
    simpa using this

variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

def radiusIndexEquiv (CD : TiltChart TD ek) : Fin CD.zc.n ≃ {l : Fin CD.zc.n // l ∉ CD.P.J} ⊕ {i : Fin TD.r // i ∈ CD.P.I} :=
  (Equiv.sumCompl (· ∈ CD.P.J)).symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) CD.P.μ.symm))

def coordIndexSplitEquiv (CD : TiltChart TD ek) : Fin TD.r ⊕ Fin CD.zc.n ⊕ Fin CD.P.e ≃
    Fin TD.r ⊕ {l : Fin CD.zc.n // l ∉ CD.P.J} ⊕ {i : Fin TD.r // i ∈ CD.P.I} ⊕ Fin CD.P.e :=
  Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (radiusIndexEquiv CD) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

theorem coord_all_eq (CD : TiltChart TD ek) (i : Fin TD.r ⊕ Fin CD.zc.n ⊕ Fin CD.P.e) :
    CD.mixedCoord.allCoords i = (CD.xbD (CD.P.σ.symm (coordIndexSplitEquiv CD i)) : TD.Kb) := by
  rcases i with a | m | k
  · rfl
  · by_cases h : m ∈ CD.P.J
    · simp [TiltChart.mixedCoord, MixedCoordinates.allCoords, TiltChart.radiusCoord, TiltChart.radiusCoordIndex, h, coordIndexSplitEquiv, radiusIndexEquiv, Equiv.sumCompl_symm_apply_of_pos h]
    · simp [TiltChart.mixedCoord, MixedCoordinates.allCoords, TiltChart.radiusCoord, TiltChart.radiusCoordIndex, h, coordIndexSplitEquiv, radiusIndexEquiv, Equiv.sumCompl_symm_apply_of_neg h]
  · rfl

def coordIndexEquiv (CD : TiltChart TD ek) : Fin (TD.r + (CD.mixedCoord.m + CD.mixedCoord.e)) ≃ Fin CD.D.n :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans ((coordIndexSplitEquiv CD).trans CD.P.σ.symm))

theorem coord_allF_eq (CD : TiltChart TD ek) (i : Fin (TD.r + (CD.mixedCoord.m + CD.mixedCoord.e))) :
    CD.mixedCoord.finCoords i = (CD.xbD (coordIndexEquiv CD i) : TD.Kb) := by
  show CD.mixedCoord.allCoords _ = _
  exact coord_all_eq CD _

theorem coord_etale_and_separable [CharP kb p] (CD : TiltChart TD ek) :
    MixedCoordsIsPBasisOfChart CD.D.Rb CD.mixedCoord ∧ MixedCoordsIsPBasis kb CD.mixedCoord := by
  have hq : ringExpChar kb = p := ringExpChar.eq kb p
  have hpb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p (fun i => CD.xbD (coordIndexEquiv CD i)) := isPBasisRing_comp_equiv (coordIndexEquiv CD) CD.pb
  have hAAb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart TD.AAb := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : (TD.AAb : Set TD.Kb) ⊆ CD.D.Rb := by
    intro x hx
    rw [CD.hRb]
    exact Algebra.subset_adjoin (Or.inl hx)
  have : IsFractionRing CD.D.Rb TD.Kb := IsFractionRing.of_field CD.D.Rb TD.Kb (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hAAb.2.1 z
    exact ⟨⟨a, hsub ha⟩, ⟨b, hsub hb⟩, rfl⟩)
  refine ⟨⟨fun i => by rw [coord_allF_eq]; exact (CD.xbD _).2, ?_⟩, ?_⟩
  · rw [hq]
    convert hpb using 2 with i
    exact Subtype.ext (coord_allF_eq CD i)
  · show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar kb) CD.mixedCoord.finCoords
    rw [hq]
    have := MixedReparametrization.TwoVariableExample.isPBasisOfRing_algebraMap_of_isFractionRing (L := TD.Kb) (Fact.out : p.Prime).pos hpb
    convert this using 2 with i
    exact coord_allF_eq CD i

end EtaleSeparableCoordinates

theorem tiltChartEtaleSeparable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    TiltChartCoordsEtaleSeparating Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD
  exact EtaleSeparableCoordinates.coord_etale_and_separable CD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
