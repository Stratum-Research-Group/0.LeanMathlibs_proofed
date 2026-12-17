import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedComponentNormBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem homogeneousComponentNormLe_of_componentBoundExtends (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (hVR : ComponentBoundExtendsFromTopPoints Λ)
    (hUO : ExistsUntiltPointOver eqv yy) (hST : ComponentNormLeOfTwistedSumBound Vp) (hTw : TwistedSumNormLeIdealNorm eqv yy) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal.HomogeneousComponentNormLe eqv yy := by
  intro hstd Ib hIi hIinv hIc J d hd hJi hJc hJ Ach L fl w hch hinv hAX hfl hsum hw
  have hAC : MonicPolynomialsHaveRoots Vp := hstd.2.2.2.2.2.2.1
  refine hVR yy.tiltData.Kh (j + yy.tiltData.r) yy.tiltData.T.F J hJi hJc Ach L fl hch hinv hAX hfl hsum ?_ w hw
  intro w hwR hwt l hl
  obtain ⟨P, hPw⟩ := hUO hstd Ach w hch hAX hwR hwt
  have hR : ∀ l ∈ L, fl l ∈ P.R := fun l _ => by rw [← hPw.1, hwR]; trivial
  classical
  let c : (Fin (j + yy.tiltData.r) → ℤ) → UntiltField Vp P.ξ := fun l => if h : fl l ∈ P.R then P.η ⟨fl l, h⟩ else 0
  have hB : ∀ θ : Fin (j + yy.tiltData.r) → Oˣ, (∀ k, Vp.v ((θ k : O) - 1) < 1) →
      (untiltFieldNorm Vp P.ξ (∑ l ∈ L, teichmullerCharValue Vp P.ξ θ l * c l) : ℝ) ≤ idealNorm yy.tiltData.T.F.X J w := by
    intro θ hθ
    have e : ∑ l ∈ L, teichmullerCharValue Vp P.ξ θ l * c l = ∑ l ∈ L.attach, teichmullerCharValue Vp P.ξ θ l.1 * P.η ⟨fl l.1, hR l.1 l.2⟩ := by
      rw [← Finset.sum_attach L (fun l => teichmullerCharValue Vp P.ξ θ l * c l)]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [c, dif_pos (hR l.1 l.2)]
    rw [e]
    exact hTw hstd Ib hIi hIinv hIc J d hd hJi hJc hJ Ach L fl w P hch hinv hAX hfl hsum hwR hPw hwt θ hθ hR
  have h1 := hST hAC P.ξ P.dist (j + yy.tiltData.r) L c _ hB l hl
  rw [hPw.2 (fl l)]
  unfold UntiltPoint.seminorm
  rw [dif_pos (hR l hl)]
  simpa only [c, dif_pos (hR l hl)] using h1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
