import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UniformizerUnitsInChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem eq_of_coord_mk_eq (CD : TiltChart TD ek) {l1 l2 : Fin CD.D.n}
    (h : Ideal.Quotient.mk (Ideal.span {CD.D.C.definingEquation p}) (CD.D.C.coord l1) = Ideal.Quotient.mk _ (CD.D.C.coord l2)) :
    l1 = l2 := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (span_p_monomial_ne_top CD)
  let _ := Ideal.Quotient.field m
  refine coord_sub_coord_not_mem_span_definingEquation (Fact.out : p.Prime) CD.D.C (Ideal.Quotient.mk m) ?_ ?_ hne (Ideal.Quotient.eq.1 h)
  · rw [← map_natCast (Ideal.Quotient.mk m) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (by simp))
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (by simp))

theorem embedding_mem_affineRing (CD : TiltChart TD ek) (a : CD.zc.A) : TD.ι (a : KV) ∈ CD.D.R := by
  have h1 : TD.ι (a : KV) ∈ CD.P.B₀ := by
    rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl h1)

theorem ofChartAlgebra_coordinate (CD : TiltChart TD ek) (i : Fin CD.zc.n) :
    ofChartAlgebra p CD.zc CD.P.J CD.P.numUnmatched (CD.zc.xA i) = ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched (CD.zc.C.coord i) := by
  simp only [ofChartAlgebra, ofChartRing, reductionModPMonomial, RingHom.comp_apply, CD.zc.hx, factorToModPMonomial, Ideal.Quotient.factor_mk]

theorem coordinates_compatible (CD : TiltChart TD ek) :
    (∀ a, CD.tiltCoord a = TD.tiltCoord a) ∧
    (∀ a, CD.q (torsorCoord p CD.zc.C CD.P.J CD.P.componentLabel a) = Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inl a)))) ∧
    (∀ m, CD.q (torsorRadiusCoord p CD.zc.C CD.P.J CD.P.numUnmatched m) = Ideal.Quotient.mk _ (CD.xbD (CD.radiusCoordIndex m))) ∧
    (∀ k, Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (CD.φb k) =
      Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k)))))) ∧
    ∀ l, ∃ g, (CD.xbD l : TD.Kb) ∈ TD.T.Fb.G.pc g := by
  obtain ⟨-, ⟨e, hxs, hX⟩, -⟩ := tie_of_mem_charts CD.mem
  have hinj := tiltReduction_injective CD.hRb (span_p_monomial_ne_top CD)
  have hexs : ∀ a, e a ∈ CD.D.C.xs := fun a => by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a)
  have hXa : ∀ a, CD.P.σ.symm (Sum.inl a) = e a := fun a => by
    obtain ⟨hv, hl⟩ := CD.P.hσX (CD.P.σ.symm (Sum.inl a)) a (by simp)
    have hXR : CD.D.XR (CD.P.σ.symm (Sum.inl a)) = CD.D.XR (e a) := Subtype.ext (by rw [hv, (hX a).1])
    apply eq_of_coord_mk_eq CD
    rw [← CD.D.hX _ hl, ← CD.D.hX _ (hexs a), hXR]
  have hXc : ∀ a, CD.tiltCoord a = TD.tiltCoord a := fun a => by
    have hxb : CD.xbD (e a) = CD.D.XRb (e a) := hinj (by rw [CD.hxbD, CD.D.hXb _ (hexs a)])
    simp only [TiltChart.tiltCoord]; rw [hXa, hxb, (hX a).2.1]
  have key : ∀ (l : Fin CD.D.n) (y : CD.D.R) (xb' : CD.D.Rb), CD.D.ι y = Ideal.Quotient.mk _ (CD.D.C.coord l) →
      CorrespondModUniformizer TD CD.g CD.hb (y : TD.Kh) (xb' : TD.Kb) →
      Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) xb' = Ideal.Quotient.mk _ (CD.xbD l) := fun l y xb' hy hc =>
    mk_eq_of_correspondModUniformizer CD.mem CD.hR CD.hRb CD.hb_ne CD.hκ hc hy (CD.hxbD l)
  refine ⟨hXc, fun a => ?_, fun m => ?_, fun k => ?_, fun l => CD.hxbW l⟩
  · by_cases ha : a ∈ CD.P.I
    · have hlab : CD.P.componentLabel a = Sum.inl (CD.P.μ ⟨a, ha⟩) := by simp [ProductDoubleChartOverData.componentLabel, ha]
      have hx : torsorCoord p CD.zc.C CD.P.J CD.P.componentLabel a = ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched (CD.zc.C.coord (CD.P.μ ⟨a, ha⟩).1) *
          torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched (Sum.inl (CD.P.μ ⟨a, ha⟩)) := by
        simp only [torsorCoord, hlab]
      rw [hx, map_mul, ← ofChartAlgebra_coordinate]
      obtain ⟨hlu, hle, -⟩ := CD.P.hlam a ha
      let w1 : CD.D.R := CD.D.XR (e a) * ↑(hlu.unit⁻¹)
      have hw1 : (w1 : TD.Kh) = TD.ι ((CD.zc.xA (CD.P.μ ⟨a, ha⟩).1 : CD.zc.A) : KV) := by
        simp only [w1]; rw [Subalgebra.coe_mul, coe_isUnit_unit_inv, (hX a).1, ← div_eq_mul_inv, hle]
      obtain ⟨y1, hy1⟩ := exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb w1
      obtain ⟨y2, hy2⟩ := exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (CD.P.lam a)
      rw [CD.q_S _ y1 (by rw [← hw1]; exact hy1), CD.q_lam a ha y2 hy2, ← map_mul, hXa]
      refine key _ (CD.D.XR (e a)) _ (CD.D.hX _ (hexs a)) ?_
      have hXw : ((CD.D.XR (e a) : CD.D.R) : TD.Kh) = (w1 : TD.Kh) * ((CD.P.lam a : CD.D.R) : TD.Kh) := by
        simp only [w1]
        rw [Subalgebra.coe_mul, coe_isUnit_unit_inv, inv_mul_cancel_right₀ (coe_ne_zero_of_isUnit hlu)]
      rw [hXw, Subalgebra.coe_mul]
      exact correspondModUniformizer_mul hy1 hy2
    · have hlab : CD.P.componentLabel a = Sum.inr (Fintype.equivFin _ ⟨a, ha⟩) := by simp [ProductDoubleChartOverData.componentLabel, ha]
      have hx : torsorCoord p CD.zc.C CD.P.J CD.P.componentLabel a =
          torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched (Sum.inr (Fintype.equivFin _ ⟨a, ha⟩)) := by
        simp only [torsorCoord, hlab]
      rw [hx, CD.q_X a ha _ (hXc a)]
  · by_cases hm : m ∈ CD.P.J
    · let i := CD.P.μ.symm ⟨m, hm⟩
      have hμ : CD.P.μ ⟨i.1, i.2⟩ = ⟨m, hm⟩ := by simp [i]
      have hθ : torsorRadiusCoord p CD.zc.C CD.P.J CD.P.numUnmatched m =
          torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched (Sum.inl (CD.P.μ ⟨i.1, i.2⟩)) := by
        rw [hμ]; simp only [torsorRadiusCoord, dif_pos hm]
      have hI : CD.radiusCoordIndex m = CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inl ⟨i.1, i.2⟩))) := by
        simp only [TiltChart.radiusCoordIndex, dif_pos hm, i]
      obtain ⟨y2, hy2⟩ := exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb (CD.P.lam i.1)
      rw [hθ, CD.q_lam i.1 i.2 y2 hy2, hI]
      exact key _ (CD.P.lam i.1) y2 (CD.P.hσlam _ ⟨i.1, i.2⟩ (by simp)) hy2
    · have hθ : torsorRadiusCoord p CD.zc.C CD.P.J CD.P.numUnmatched m = ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched (CD.zc.C.coord m) := by
        simp only [torsorRadiusCoord, dif_neg hm]
      have hI : CD.radiusCoordIndex m = CD.P.σ.symm (Sum.inr (Sum.inl ⟨m, hm⟩)) := by
        simp only [TiltChart.radiusCoordIndex, dif_neg hm]
      let y : CD.D.R := ⟨TD.ι ((CD.zc.xA m : CD.zc.A) : KV), embedding_mem_affineRing CD _⟩
      obtain ⟨y2, hy2⟩ := exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb y
      rw [hθ, ← ofChartAlgebra_coordinate, CD.q_S _ y2 hy2, hI]
      refine key _ y y2 ?_ hy2
      rw [CD.P.hΦ (CD.zc.xA m) y (CD.zc.C.coord m) rfl (CD.zc.hx m),
        CD.P.hσy (CD.P.σ.symm (Sum.inr (Sum.inl ⟨m, hm⟩))) ⟨m, hm⟩ (by simp)]
  · exact key _ (CD.P.phi k) (CD.φb k) (CD.P.hσphi _ k (by simp)) (CD.φb_cpt k)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltChartCoordinatesCompatible (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : TiltChartCoordinatesCompatible Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD
  exact ChartCoordinates.coordinates_compatible CD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
