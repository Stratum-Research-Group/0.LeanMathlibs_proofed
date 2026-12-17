import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ValuationOneUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CommonCenterOfChartLifts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometryCondition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem linkedChartGeometryCondition_of_centerInBothChartsOfLifts (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension.CommonPointGeneralizes Vp) (h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension.ExistsCenterInBothChartsOfChartLifts Λ)
    (h3 : ChartPointExtension.IsUnitOfIsUnitConstantCoeff p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.GluingConditionOfBasis Vp Λ kb := by
  intro hJ red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _hred _hek _hX _hG _hπ _hp hN hF0 hbase hloc hAC
    _hSF hstd hLinkedChartBase i i' R hi hi' hRi hRi' φ _hφ0 hφ1 P j τ j' τ' hP hj hj' hv hred_i
  obtain ⟨R', hR'1, hR'2, hR'π, hR'u⟩ := h2 p kb red t K₀ KV F₀ N X' V O Vp hN hF0 hbase hloc hAC hstd _ _ _ _
    (G.L i).tauData (G.L i').tauData P j τ j' τ' hP hj hj'
  obtain ⟨d, Jn, m, _w, _, ⟨a0, ha0, hdU, -⟩, _, hJC⟩ := hJ K₀ KV p kb red t F₀ N X' V O Vp hN hF0 hbase hloc hAC hstd _ _ _ _ R'
    (G.L i).tauData (G.L i').tauData hR'1 hR'2 hR'π
  have hd1 : Vp.v (WittVector.constantCoeff (j d)) = 1 := by
    obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective ((G.L i).tauData.c.fch.ι a0)
    refine v_constantCoeff_eq_one_of_mk_eq Vp hj.2.1 (ha0.trans ?_) (hR'u a0 s0 hs0 hdU)
    rw [reductionModPMonomial, RingHom.comp_apply, ← hs0]; rfl
  have hjd : IsUnit (j d) := h3 _ (isUnit_of_v_eq_one Vp _ hd1)
  obtain ⟨R'', hRR, φ'', hR''1, hR''2, hφ'', hunit⟩ := h1 kb KY (G.A i) (G.A i') R hi hi' hRi hRi' φ
  have hi'' : G.A i ≤ R'' := hi.trans hRR
  have hi''' : G.A i' ≤ R'' := hi'.trans hRR
  have hle : Ideal.span {G.πA i} ≤ (Ideal.span {(⟨G.πA i, hi'' (G.πA i).2⟩ : R'')}).comap
      (Subalgebra.inclusion hi'').toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.subset_span rfl)
  let u'' : (G.L i).CoordAlgebra →+* R'' ⧸ Ideal.span {(⟨G.πA i, hi'' (G.πA i).2⟩ : R'')} :=
    (Ideal.quotientMap _ (Subalgebra.inclusion hi'').toRingHom hle).comp (G.sE i)
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi'' (G.πA i) (G.sE i) _ u'' := by
    intro e c hc
    simp only [u'', RingHom.comp_apply, ← hc, Ideal.quotientMap_mk]
    rfl
  choose c hc using fun s : (G.L i).tauData.c.S =>
    Ideal.Quotient.mk_surjective (G.sE i (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p _ _ _ ((G.L i).eS s)))
  have hL : ∀ s, u'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p _ _ _ ((G.L i).eS s)) = Ideal.Quotient.mk _ ⟨(c s : KY), hi'' (c s).2⟩ :=
    fun s => hlift _ _ (hc s)
  have hcong : ∀ s, φ ⟨(c s : KY), hi (c s).2⟩ - WittVector.constantCoeff (j s) ∈
      Ideal.span {φ ⟨G.πA i, hi (G.πA i).2⟩} := fun s => hred_i.1 s (c s) (hc s)
  have hcd : Vp.v (φ ⟨(c d : KY), hi (c d).2⟩) = 1 := v_eq_one_of_sub_mem_span Vp _ _ _ hd1 hφ1 (hcong d)
  have hU : IsUnit (u'' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p _ _ _ ((G.L i).eS d))) := by
    rw [hL d]
    exact (hunit _ hcd).map (Ideal.Quotient.mk _)
  have key : ∀ c', WittVector.constantCoeff (j d) ^ m * φ ⟨G.bY i' c', hi' (G.bY i' c').2⟩ -
      ∑ c0, WittVector.constantCoeff (j (Jn c' c0)) * φ ⟨G.bY i c0, hi (G.bY i c0).2⟩ ∈
      Ideal.span {∏ c0, τ c0 ^ (G.L i).tauData.c.C.α c0} := by
    intro c'
    have hB := hLinkedChartBase i i' R'' hi'' hi''' hR''1 hR''2 u'' hlift d Jn m hJC hU c'
    simp only [hL] at hB
    let z : R := ⟨(c d : KY), hi (c d).2⟩ ^ m * ⟨G.bY i' c', hi' (G.bY i' c').2⟩ -
      ∑ c0, ⟨(c (Jn c' c0) : KY), hi (c (Jn c' c0)).2⟩ * ⟨G.bY i c0, hi (G.bY i c0).2⟩
    have hz : Subalgebra.inclusion hRR z ∈ Ideal.span {(⟨G.πA i, hi'' (G.πA i).2⟩ : R'')} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [z, map_sub, map_mul, map_pow, map_sum]
      rw [sub_eq_zero]
      exact hB
    obtain ⟨t0, ht⟩ := Ideal.mem_span_singleton'.mp hz
    have hφz : φ z ∈ Ideal.span {φ ⟨G.πA i, hi (G.πA i).2⟩} := by
      refine Ideal.mem_span_singleton'.mpr ⟨φ'' t0, ?_⟩
      have e1 : φ z = φ'' (Subalgebra.inclusion hRR z) := (RingHom.congr_fun hφ'' z).symm
      have e2 : φ ⟨G.πA i, hi (G.πA i).2⟩ = φ'' ⟨G.πA i, hi'' (G.πA i).2⟩ :=
        (RingHom.congr_fun hφ'' ⟨G.πA i, hi (G.πA i).2⟩).symm
      rw [e1, e2, ← map_mul, ht]
    have hφz' : φ ⟨(c d : KY), hi (c d).2⟩ ^ m * φ ⟨G.bY i' c', hi' (G.bY i' c').2⟩ -
        ∑ c0, φ ⟨(c (Jn c' c0) : KY), hi (c (Jn c' c0)).2⟩ * φ ⟨G.bY i c0, hi (G.bY i c0).2⟩ ∈
        Ideal.span {φ ⟨G.πA i, hi (G.πA i).2⟩} := by
      simpa only [z, map_sub, map_mul, map_pow, map_sum] using hφz
    rw [← span_singleton_eq_of_v_eq Vp _ _ hv]
    exact pow_mul_sub_sum_mul_mem_of_sub_mem _ _ _ _ _ _ _ m (hcong d) (fun c0 => hcong (Jn c' c0)) hφz'
  exact fun jb jb' => hJC hAC P j τ j' τ' hj hj' hjd _ _ key jb jb'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LinkedChartGeometryCondition
