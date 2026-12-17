import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.CongruenceModulo
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

theorem congrMod_of_mem_range (H : TwoChartsAtPoint C₁ C₂ R T) (ut : LocalizationAtUnitImage H →+* R ⧸ Ideal.span {T})
    (h1 : ut.comp (algebraMap (TorsorAlgebra p C₁.zc.C C₁.P.J C₁.P.numUnmatched) (LocalizationAtUnitImage H)) = torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le)
    (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb TD.Kb) (hEq : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set TD.Kb) (q.τ f))
    (hfix : q.τ (T : TD.Kb) = MvPowerSeries.C (T : TD.Kb)) (hX : ∀ k, q.τ (TD.tiltCoord k) = MvPowerSeries.C (TD.tiltCoord k))
    (hθ : ∀ i, ∃ w, q.τ (C₁.radiusCoord i) = MvPowerSeries.C (C₁.radiusCoord i) + MvPowerSeries.C (T : TD.Kb) * MvPowerSeries.X w) :
    ∀ x : R, Ideal.Quotient.mk _ x ∈ ut.range → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R (T : TD.Kb) (q.τ x) x := by
  have hgen : ∀ v, ∃ xv : R, Ideal.Quotient.mk _ xv =
      torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (polynomialToTorsorAlgebra p kb C₁.zc.C C₁.P.J C₁.P.componentLabel (MvPolynomial.X v)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R (T : TD.Kb) (q.τ xv) xv := by
    intro v
    rw [polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X']
    rcases v with k | i
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_left_le (C₁.xbD (C₁.P.σ.symm (Sum.inl k))), (torsorAlgebraToResidueQuotient_torsorCoord H C₁ H.tiltAffineRing_left_le k).symm, ?_⟩
      have hc : ((Subalgebra.inclusion H.tiltAffineRing_left_le (C₁.xbD (C₁.P.σ.symm (Sum.inl k))) : R) : TD.Kb) = TD.tiltCoord k :=
        (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek C₁).1 k
      intro d
      rw [hc, hX k, sub_self, map_zero]
      exact zero_mem _
    · refine ⟨Subalgebra.inclusion H.tiltAffineRing_left_le (C₁.xbD (C₁.radiusCoordIndex i)), (torsorAlgebraToResidueQuotient_torsorRadiusCoord H C₁ H.tiltAffineRing_left_le i).symm, ?_⟩
      obtain ⟨w, h⟩ := hθ i
      intro d
      change coeff d (q.τ (C₁.radiusCoord i) - MvPowerSeries.C (C₁.radiusCoord i)) ∈ _
      rw [h, add_sub_cancel_left, coeff_C_mul]
      refine Submodule.mem_span_singleton.2 ⟨⟨coeff d (MvPowerSeries.X w), ?_⟩, ?_⟩
      · rw [coeff_X]; split_ifs
        · exact one_mem _
        · exact zero_mem _
      · rw [Subalgebra.smul_def]; ring
  have hP : ∀ x : IntegralCoordinateRing kb TD.r C₁.zc.n, ∃ a' : R, Ideal.Quotient.mk _ a' =
      ut (((algebraMap (TorsorAlgebra p C₁.zc.C C₁.P.J C₁.P.numUnmatched) (LocalizationAtUnitImage H)).comp
        (polynomialToTorsorAlgebra p kb C₁.zc.C C₁.P.J C₁.P.componentLabel)) x) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R (T : TD.Kb) (q.τ a') a' := by
    intro x
    rw [RingHom.comp_apply, ← RingHom.comp_apply ut, h1]
    induction x using MvPolynomial.induction_on with
    | C c =>
      refine ⟨((c.down : ℤ) : R), ?_, ?_⟩
      · rw [polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_C, map_intCast]
        exact (map_intCast _ _).symm
      · intro d
        rw [SubringClass.coe_intCast, map_intCast, map_intCast, sub_self, map_zero]
        exact zero_mem _
    | add f g hf hg =>
      obtain ⟨a₁, e₁, m₁⟩ := hf
      obtain ⟨a₂, e₂, m₂⟩ := hg
      exact ⟨a₁ + a₂, by rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, e₁, e₂],
        by rw [AddMemClass.coe_add, map_add]; exact congrMod_add R _ m₁ m₂⟩
    | mul_X f v hf =>
      obtain ⟨a₁, e₁, m₁⟩ := hf
      obtain ⟨xv, ev, mv⟩ := hgen v
      exact ⟨a₁ * xv, by rw [map_mul, map_mul, map_mul, e₁, ev],
        by rw [MulMemClass.coe_mul, map_mul]; exact congrMod_mul R _ (hEq xv xv.2) a₁.2 m₁ mv⟩
  exact congrMod_of_formallyUnramified R T q hEq (IntegralCoordinateRing kb TD.r C₁.zc.n) (LocalizationAtUnitImage H)
    ((algebraMap (TorsorAlgebra p C₁.zc.C C₁.P.J C₁.P.numUnmatched) (LocalizationAtUnitImage H)).comp (polynomialToTorsorAlgebra p kb C₁.zc.C C₁.P.J C₁.P.componentLabel))
    (formallyUnramified_localization_comp C₁ _) ut hfix hP

theorem reduceMod_eq_C_of_congrMod {E : Type u} [CommRing E] (tl : E →+* R ⧸ Ideal.span {T}) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb TD.Kb) (x : R)
    (e : E) (hx : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set TD.Kb) (q.τ x)) (hm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R (T : TD.Kb) (q.τ x) x)
    (hxe : Ideal.Quotient.mk _ x = tl e) :
    reductionModT R T (q.τ x) hx = MvPowerSeries.map tl (MvPowerSeries.C (σ := Fin q.N) e) := by
  rw [MvPowerSeries.map_C]
  ext d
  change Ideal.Quotient.mk _ ⟨coeff d (q.τ x), hx d⟩ = coeff d (MvPowerSeries.C (tl e))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hm d)
  rw [map_sub, coeff_C] at hr
  rw [coeff_C]
  split_ifs with hd
  · rw [← hxe, Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    rw [if_pos hd] at hr
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    exact hr
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    rw [if_neg hd, sub_zero] at hr
    simp only [MulMemClass.coe_mul]
    exact hr

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
