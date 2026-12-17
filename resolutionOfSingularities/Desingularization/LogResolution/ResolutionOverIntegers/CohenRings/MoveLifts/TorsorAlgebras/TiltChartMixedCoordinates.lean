import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorusVarietyOfTiltCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartMixedData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DoubleChartTie
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace TiltChartMixedData

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem exists_exponent_eq_mul_of_windowHypotheses (CD : TiltChart TD ek) (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j) (eqv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV → Prop) (V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (hwin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv V Tv r₀) (hFVX : FV.X = V)
    (hFVπ : FV.π = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) : 0 < r₀ ∧ ∃ γ : Fin TD.r → ℕ, ∀ a, TD.α a = r₀ * γ a := by
  obtain ⟨-, -, -, -, -, hmono, hpow, -⟩ := hwin
  have hr : 0 < r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h | h
    · have hR : CD.R0 ∈ V := hFVX ▸ CD.zc.sub CD.R0_mem
      obtain ⟨g, -, hg⟩ := hmono.2.2 _ hR
      have hb := CD.R0_bd
      rw [hFVX, hFVπ, pullback_pullback_of_mem F.X V F.π hR, hpow _ hR g hg, h, pow_zero] at hb
      exact (hb (Submodule.subset_span (Set.mem_singleton (1 : KV)))).elim
    · exact h
  refine ⟨hr, ?_⟩
  have hTm := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨γ, hγ, -⟩ := hTm Tv r₀ hr (by
    intro R hR
    rw [hFVX] at hR
    obtain ⟨t, -, ht⟩ := hmono.2.2 R hR
    refine ⟨t, ht, ?_⟩
    rw [hFVX, hFVπ, pullback_pullback_of_mem F.X V F.π hR]
    exact hpow R hR t ht)
  exact ⟨γ, hγ⟩

def coordIndexEquiv (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) :
    Fin TD.r ⊕ Fin n0 ⊕ Fin e0 ≃ Fin CD.D.n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (finCongr hn.symm) (finCongr he.symm))).trans
    ((EtaleSeparableCoordinates.coordIndexSplitEquiv CD).trans CD.P.σ.symm)

theorem tiltCoords_coordIndexEquiv (CD : TiltChart TD ek) {n0 e0 : ℕ} (hn : CD.zc.n = n0) (he : CD.P.e = e0) (q : Fin TD.r ⊕ Fin n0 ⊕ Fin e0) :
    (CD.xbD (coordIndexEquiv CD hn he q) : TD.Kb) =
      CD.mixedCoord.allCoords ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (finCongr hn.symm) (finCongr he.symm))) q) :=
  (EtaleSeparableCoordinates.coord_all_eq CD _).symm

end TiltChartMixedData

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChartMixedData in
theorem tiltChartMixedDataNonempty (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    : TiltChartMixedDataNonempty Vp Λ kb := by
  intro hovl hadd red mt t KV _ _ j F eqv V Tv r₀ FV TD ek m CD _hB hFVX _hFVG hFVπ hFVp hFp hek hwin hcov _ hdim hm
  obtain ⟨hr, γ, hα⟩ := exists_exponent_eq_mul_of_windowHypotheses (CD ⟨0, hm⟩) F eqv V Tv r₀ hwin hFVX hFVπ
  obtain ⟨F', hX, hXsub, hpc, hπ, hpp⟩ := exists_torusVarietyWithBoundary_of_tiltCharts CD hm
  have hn : ∀ a, (CD a).zc.n = (CD ⟨0, hm⟩).zc.n := fun a => (hdim a ⟨0, hm⟩).1
  have he : ∀ a, (CD a).P.e = (CD ⟨0, hm⟩).P.e := fun a => (hdim a ⟨0, hm⟩).2
  have hp : FV.p = p := hFVp.trans hFp
  have hFT : ∀ a, (residueFieldToTorsorAlgebraOfChart p ek (CD a).kap (CD a).P.J (CD a).P.numUnmatched).FiniteType :=
    fun a => reducedChartAlgebraCondition Λ kb red t ek KV _ _ (CD a).zc (CD a).kap _ _ (CD a).zc.chart.1
  let Y := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChartMixedData.atlas F' CD hn he γ hα hr hFT hX hXsub hpc hπ hovl hadd hp hek
  let I := ExistsInputOfAtlas.toInputData Y
  let D := I.toData (mixedChartLiftDataCompatible_of_adaptedToChartOfInvariantModT kb (TiltFrameReduction.adaptedToChartOfInvariantModT kb) TD.Kb F' I)
  obtain ⟨mA, mB, c, hctor, hcM, hmA, hmB⟩ := existsMixedPresentationChain kb TD.Kb F' D
  have hFb : ∀ R ∈ F'.X, R ∈ TD.T.Fb.X := fun R hR => by
    obtain ⟨a, ha⟩ := hX R hR
    exact (TD.T.chRb _ (CD a).mem).2.1 ha
  refine ⟨{
    A := { K := TD.Kb, j := j + TD.r, F := F', c := c, pp := hpp }
    D := D
    tor_eq := hctor
    r₀_eq := rfl
    chain := ⟨mA, mB, hcM, hmA, hmB⟩
    ib := AlgHom.id kb TD.Kb
    prod := {
      N1 := 0
      β := Fin.elim0
      indep := algebraicIndependent_empty_type
      gen := eq_top_iff.2 fun x _ => IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
      tiltChart := fun i => (CD i).D
      tiltChart_mem := fun i => (CD i).mem
      hh := fun _ => 1
      A_eq := fun i => (productChart_id_fin_zero_one _ _).symm
      hh_pol := fun i => ⟨1, fun d => by
          rw [MvPolynomial.coeff_one]
          split_ifs
          · exact one_mem _
          · exact zero_mem _, by simp, 0, zero_mem _, by simp⟩
      cover := hcov
      graded := fun i => ⟨isGradedSubalgebra_of_component_le F'.G hpc (CD i).invRb, (CD i).doubleChart_tie⟩
      r_eq := rfl
      X_eq := fun _ => rfl
      T_eq := ⟨γ, hα, rfl⟩
      π_eq := fun R' hR' => by
        change F'.π R' = _
        rw [hπ R' hR', comap_algHom_id, AlgHom.coe_id, Set.image_id, TD.clauses.2.2.2.2.2.2.2.1 R' (hFb R' hR'),
          spanIn_spanIn]
      j_eq := rfl
      G_eq := fun l f hf => hpc l f hf
      β_wt := fun b => Fin.elim0 b
      ω_eq := fun _ _ => rfl
      coord := fun i => ⟨(CD ⟨0, hm⟩).P.e, rfl, coordIndexEquiv (CD i) (hn i) (he i), (CD i).xbD, 1, (CD i).hxbD,
        fun a => by
          change ((CD i).xbD (coordIndexEquiv (CD i) (hn i) (he i) (Sum.inl a)) : TD.Kb) = TD.tiltCoord a
          rw [tiltCoords_coordIndexEquiv]
          exact (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (CD i)).1 a,
        fun m' => by
          change ((CD i).xbD (coordIndexEquiv (CD i) (hn i) (he i) (Sum.inr (Sum.inl m'))) : TD.Kb) = _
          rw [tiltCoords_coordIndexEquiv]
          rfl,
        fun e => by
          change ((CD i).xbD (coordIndexEquiv (CD i) (hn i) (he i) (Sum.inr (Sum.inr e))) : TD.Kb) = _
          rw [tiltCoords_coordIndexEquiv]
          rfl,
        by simp, fun b => Fin.elim0 b⟩ }
    e := Equiv.refl _
    productChart_eq := fun _ => rfl
    hA := fun i => (Subalgebra.map_id _).symm
    hCB := fun _ => rfl
    σA := fun i => finCongr (hn i)
    hθ := fun i l => by
      change (CD i).radiusCoord (Fin.cast (hn i).symm (Fin.cast (hn i) l)) = (CD i).radiusCoord l
      exact congrArg _ (Fin.ext rfl)
    σω := fun i => finCongr (he i)
    hω := fun i k => by
      change (CD i).unitCoord (Fin.cast (he i).symm (Fin.cast (he i) k)) = (CD i).unitCoord k
      exact congrArg _ (Fin.ext rfl)
    γ := γ
    hγ := hα
    hT := rfl }⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
