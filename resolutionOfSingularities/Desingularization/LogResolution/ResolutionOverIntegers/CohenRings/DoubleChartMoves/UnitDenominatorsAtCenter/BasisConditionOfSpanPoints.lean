import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartTransitionModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem basisConditionOfLiesUnder_of_memSpanOfPoints (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    (h1 : IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb → ChartPointExtension.MemSpanOfPointsOnChartLocalRing Vp kb)
    (h3 : ChartPointExtension.IsUnitOfIsUnitConstantCoeff p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.BasisConditionOfLiesUnder Vp Λ kb := by
  intro hUnitDenomAtCenter hInj hTrans hTr red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _hred _hek hX hG hπ hp hN hF₀
    hbase hloc hac hsf hstd hU
  intro i i' R hi hi' hRi hRi' u hu d Jn m hJ hud c'
  classical
  obtain ⟨cd, hcd⟩ := Ideal.Quotient.mk_surjective
    (G.sE i (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p (G.L i).doubleChart.zc.C (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched ((G.L i).eS d)))
  choose cJ hcJ using fun c => Ideal.Quotient.mk_surjective
    (G.sE i (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p (G.L i).doubleChart.zc.C (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched ((G.L i).eS (Jn c' c))))
  rw [hu _ cd hcd] at hud ⊢
  rw [Finset.sum_congr rfl fun c _ => by rw [hu _ (cJ c) (hcJ c)]]
  let πR : R := ⟨G.πA i, hi (G.πA i).2⟩
  let cdR : R := ⟨cd, hi cd.2⟩
  let cJR : Fin (G.L i).tauData.cB.n → R := fun c => ⟨cJ c, hi (cJ c).2⟩
  let bR' : R := ⟨G.bY i' c', hi' (G.bY i' c').2⟩
  let bR : Fin (G.L i).tauData.cB.n → R := fun c => ⟨G.bY i c, hi (G.bY i c).2⟩
  rw [← sub_eq_zero]
  have hz : cdR ^ m * bR' - ∑ c, cJR c * bR c ∈ Ideal.span {πR} := by
    let x : Fin TD.r → R := fun k => ⟨G.ib (TD.tiltCoord k), (G.hprime i R hRi k).1⟩
    have hx : ∀ k, Prime (x k) ∨ IsUnit (x k) := fun k => (G.hprime i R hRi k).2
    have hπx : ∏ k, x k ^ TD.α k = πR := by
      apply Subtype.ext
      simp only [x, πR, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
      rw [(G.hπA i).1, tiltEmbedding_tiltUniformizer]
    rw [← hπx]
    refine h1 hUnitDenomAtCenter hsf KY (G.A i) R (G.chart i) hRi x TD.α hx _ ?_
    intro φ hne hlt hDL
    rw [hπx] at hne hlt hDL ⊢
    obtain ⟨P, j, τ, -, -, hP, hlift, -, hv, hred, -⟩ := hU i i' R hi hi' hRi hRi' φ hne hlt
    let φi := tiltChartPoint G hi φ
    let φi' := tiltChartPoint G hi' φ
    have hag : ∀ (y : (G.L i).doubleChart.D.Rb) (y' : (G.L i').doubleChart.D.Rb), (y : TD.Kb) = y' → φi y = φi' y' :=
      fun y y' h => by simp only [φi, φi', tiltChartPoint_apply]; congr 1; exact Subtype.ext (by simp [h])
    have hπi : φi (G.L i).doubleChart.D.πRb = φ πR := by
      simp only [φi, tiltChartPoint_apply]; congr 1; exact Subtype.ext (G.hπA i).1.symm
    have hπi' : φi' (G.L i').doubleChart.D.πRb = φ πR := by rw [← hag _ _ (tiltUniformizer_coe_eq G i i'), hπi]
    have hDLi : IsDVRLike Vp φi (G.L i).doubleChart.D.πRb (∑ k, TD.α k) := fun y => by rw [hπi]; exact hDL _
    have hDLi' : IsDVRLike Vp φi' (G.L i').doubleChart.D.πRb (∑ k, TD.α k) := fun y => by rw [hπi']; exact hDL _
    have hUnd : (G.L i).LiesUnder φi j τ := ⟨by rw [hπi]; exact hv, fun s y hy => by
      rw [hπi]; exact hred.1 s ⟨G.ib y, G.hRb i y⟩ (G.hsE i _ y hy).symm⟩
    have hd : φ cdR - WittVector.constantCoeff (j d) ∈ Ideal.span {φ πR} := hred.1 d cd hcd
    have hunit : IsUnit (j d) := by
      obtain ⟨w, hw⟩ := hud.exists_right_inv
      obtain ⟨w0, rfl⟩ := Ideal.Quotient.mk_surjective w
      have h0 : cdR * w0 - 1 ∈ Ideal.span {πR} :=
        Ideal.Quotient.eq.mp (by rw [map_mul, map_one]; exact hw)
      have h0' : φ cdR * φ w0 - 1 ∈ Ideal.span {φ πR} := by
        rw [← map_mul, ← map_one φ, ← map_sub]
        exact Ideal.mem_span_singleton.mpr (map_dvd φ (Ideal.mem_span_singleton.mp h0))
      exact h3 _ (isUnit_of_v_eq_one Vp _ (v_eq_one_of_sub_mem_span Vp hlt hd (v_eq_one_of_mul_sub_one_mem_span Vp hlt h0')))
    let γ : ∀ a, Fin (G.L a).tauData.cB.n → O := fun a k => φ ⟨G.β a k, hi (G.hβ i a k)⟩
    have hb : ∀ a' (ha : G.A a' ≤ R) c, φ ⟨G.bY a' c, ha (G.bY a' c).2⟩ =
        ∑ a, ∑ k, tiltChartPoint G ha φ (G.r a' a c k) * γ a k := by
      intro a' ha c
      have e : (⟨G.bY a' c, ha (G.bY a' c).2⟩ : R) = ∑ a, ∑ k,
          (⟨G.ib (G.r a' a c k : TD.Kb), ha (G.hRb a' _)⟩ : R) * ⟨G.β a k, hi (G.hβ i a k)⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
        exact G.hbY a' c
      rw [e]; simp only [map_sum, map_mul]; rfl
    show φ (cdR ^ m * bR' - ∑ c, cJR c * bR c) ∈ Ideal.span {φ πR}
    rw [map_sub, map_mul, map_pow, map_sum]
    simp only [map_mul]
    rw [hb i' hi' c']
    simp only [bR, hb i hi]
    rw [← hπi]
    exact pow_mul_sum_sub_sum_mul_sum_mem_of_sub_mem _ (φ cdR) (WittVector.constantCoeff (j d)) (fun c => φ (cJR c))
      (fun c => WittVector.constantCoeff (j (Jn c' c))) m (fun a => ∑ k, φi' (G.r i' a c' k) * γ a k)
      (fun c a => ∑ k, φi (G.r i a c k) * γ a k) (by rw [hπi]; exact hd)
      (fun c => by rw [hπi]; exact hred.1 _ (cJ c) (hcJ c))
      (fun a => chartTransition_sub_mem_span_tiltUniformizer hInj hTrans hTr hX hG hπ hp hN hF₀ hbase hloc hac hstd G i i' a φi φi' hag
        (by rw [hπi]; exact hne) (by rw [hπi]; exact hlt) hDLi hDLi' P j τ hP hlift hUnd d Jn m hJ hunit (γ a) c')
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hz
  simp only [map_sub, map_mul, map_pow, map_sum] at hz
  exact hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint
