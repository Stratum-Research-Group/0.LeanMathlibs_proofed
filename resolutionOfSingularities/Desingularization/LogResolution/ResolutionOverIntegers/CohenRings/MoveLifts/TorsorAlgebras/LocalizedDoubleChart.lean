import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductDoubleChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AwayLocalizationLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb}

structure IsLocalizedDoubleChart (TD : TiltProductData Vp Λ kb red KV t j FV) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb) (g : TD.AA)
    (hb : TD.AAb) : Prop where
  hD : D ∈ TD.T.ch
  hg : (g : TD.Kh) ≠ 0
  hRg : D.R = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse TD.AA (g : TD.Kh)
  hb0 : (hb : TD.Kb) ≠ 0
  hRb : D.Rb = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse TD.AAb (hb : TD.Kb)
  hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb

theorem coe_tiltBoundary_eq_monomial (hD : D ∈ TD.T.ch) : (D.πRb : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by
  obtain ⟨-, -, -, h, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts hD
  exact h

theorem awayOfField_eq_away {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (h : K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A h := rfl

variable {g : TD.AA} {hb : TD.AAb}

theorem IsLocalizedDoubleChart.affineRing_eq_away (H : IsLocalizedDoubleChart TD D g hb) : D.R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AA (g : TD.Kh) := H.hRg.trans (awayOfField_eq_away _ _)

theorem IsLocalizedDoubleChart.tiltAffineRing_eq_away (H : IsLocalizedDoubleChart TD D g hb) : D.Rb = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AAb (hb : TD.Kb) := H.hRb.trans (awayOfField_eq_away _ _)

noncomputable def tiltQuotientToQuotient (H : IsLocalizedDoubleChart TD D g hb) :
    (TD.AAb ⧸ Ideal.span {∏ i, TD.XbA i ^ TD.α i}) →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away)).toRingHom) (by
    intro b hb'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb'
    have e : Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) (∏ i, TD.XbA i ^ TD.α i) = D.πRb :=
      Subtype.ext (by rw [coe_tiltBoundary_eq_monomial H.hD]; simp)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, e]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), mul_zero])

theorem tiltQuotientMap_mk (H : IsLocalizedDoubleChart TD D g hb) (b : TD.AAb) :
    tiltQuotientToQuotient H (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) b) := rfl

noncomputable def chartAlgebraToQuotient (H : IsLocalizedDoubleChart TD D g hb) : TD.AA →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  (tiltQuotientToQuotient H).comp (TD.residueEquiv.toRingHom.comp (Ideal.Quotient.mk _))

theorem chartAlgebraToTiltQuotient_apply (H : IsLocalizedDoubleChart TD D g hb) (a : TD.AA) : chartAlgebraToQuotient H a = tiltQuotientToQuotient H (TD.residueEquiv (Ideal.Quotient.mk _ a)) := rfl

theorem chartAlgebraToTiltQuotient_denominator (H : IsLocalizedDoubleChart TD D g hb) : chartAlgebraToQuotient H g = Ideal.Quotient.mk _ (Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) hb) := by
  rw [chartAlgebraToTiltQuotient_apply, H.hκ, tiltQuotientMap_mk]

theorem isUnit_inclusion_tiltDenominator (H : IsLocalizedDoubleChart TD D g hb) : IsUnit (Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) hb) := by
  have hinv : (hb : TD.Kb)⁻¹ ∈ D.Rb := by rw [H.tiltAffineRing_eq_away]; exact inv_mem_adjoinInverse _ _
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ H.hb0)⟩

theorem isUnit_chartAlgebraToTiltQuotient_denominator (H : IsLocalizedDoubleChart TD D g hb) : IsUnit (chartAlgebraToQuotient H g) := by
  rw [chartAlgebraToTiltQuotient_denominator]; exact (isUnit_inclusion_tiltDenominator H).map _

noncomputable def ringToTiltQuotient (H : IsLocalizedDoubleChart TD D g hb) : D.R →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  liftAdjoinInverse H.hg H.affineRing_eq_away (chartAlgebraToQuotient H) (isUnit_chartAlgebraToTiltQuotient_denominator H)

theorem reductionToTilt_of_counterpart (H : IsLocalizedDoubleChart TD D g hb) (x : D.R) (xb : D.Rb) (h : CorrespondModUniformizer TD g hb (x : TD.Kh) (xb : TD.Kb)) :
    ringToTiltQuotient H x = Ideal.Quotient.mk _ xb := by
  obtain ⟨m, a, b, hx, hxb, hab⟩ := h
  have h1 := awayLift_mul_pow H.hg H.affineRing_eq_away (chartAlgebraToQuotient H) (isUnit_chartAlgebraToTiltQuotient_denominator H) x m a hx
  rw [chartAlgebraToTiltQuotient_apply H a, hab, tiltQuotientMap_mk, chartAlgebraToTiltQuotient_denominator] at h1
  have e : Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) b = xb * Subalgebra.inclusion (le_of_eq_away H.tiltAffineRing_eq_away) hb ^ m :=
    Subtype.ext (by push_cast; exact hxb.symm)
  rw [e, map_mul, map_pow] at h1
  exact (((isUnit_inclusion_tiltDenominator H).map (Ideal.Quotient.mk (Ideal.span {D.πRb}))).pow m).mul_left_inj.1 h1

theorem exists_tiltCounterpart (H : IsLocalizedDoubleChart TD D g hb) (x : D.R) : ∃ xb : D.Rb, CorrespondModUniformizer TD g hb (x : TD.Kh) (xb : TD.Kb) := by
  obtain ⟨m, a, ha⟩ := exists_pow_mul_eq_of_away H.hg H.affineRing_eq_away x
  obtain ⟨b, hb'⟩ := Ideal.Quotient.mk_surjective (TD.residueEquiv (Ideal.Quotient.mk _ a))
  have hinv : (hb : TD.Kb)⁻¹ ^ m ∈ D.Rb := by rw [H.tiltAffineRing_eq_away]; exact pow_mem (inv_mem_adjoinInverse _ _) m
  refine ⟨⟨(b : TD.Kb) * (hb : TD.Kb)⁻¹ ^ m, mul_mem (le_of_eq_away H.tiltAffineRing_eq_away b.2) hinv⟩, m, a, b, ha, ?_, hb'.symm⟩
  simp only
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ H.hb0, one_pow, mul_one]

theorem exists_reductionToTilt_eq_mk (H : IsLocalizedDoubleChart TD D g hb) (f : D.Rb) : ∃ y : D.R, ringToTiltQuotient H y = Ideal.Quotient.mk _ f := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoinInverse hb.2 H.hb0 (show (f : TD.Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AAb hb by rw [← H.tiltAffineRing_eq_away]; exact f.2)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (TD.residueEquiv.symm (Ideal.Quotient.mk _ ⟨_, hn⟩))
  have hinv : (g : TD.Kh)⁻¹ ^ n ∈ D.R := by rw [H.affineRing_eq_away]; exact pow_mem (inv_mem_adjoinInverse _ _) n
  refine ⟨⟨(a : TD.Kh) * (g : TD.Kh)⁻¹ ^ n, mul_mem (le_of_eq_away H.affineRing_eq_away a.2) hinv⟩, reductionToTilt_of_counterpart H _ _ ⟨n, a, ⟨_, hn⟩, ?_, ?_, ?_⟩⟩
  · simp only
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ H.hg, one_pow, mul_one]
  · simp only; ring
  · rw [ha, RingEquiv.apply_symm_apply]

theorem reductionToTilt_chartAlgebra (H : IsLocalizedDoubleChart TD D g hb) (a : TD.AA) :
    ringToTiltQuotient H ⟨a, le_of_eq_away H.affineRing_eq_away a.2⟩ = tiltQuotientToQuotient H (TD.residueEquiv (Ideal.Quotient.mk _ a)) :=
  awayLift_inclusion H.hg H.affineRing_eq_away (chartAlgebraToQuotient H) (isUnit_chartAlgebraToTiltQuotient_denominator H) a

theorem reductionToTilt_coordMonomial (H : IsLocalizedDoubleChart TD D g hb) (z : D.R) (hz : (z : TD.Kh) = ∏ i, TD.coord i ^ TD.α i) : ringToTiltQuotient H z = 0 := by
  have e : z = ⟨(((∏ i, TD.XA i ^ TD.α i : TD.AA)) : TD.Kh), le_of_eq_away H.affineRing_eq_away (∏ i, TD.XA i ^ TD.α i).2⟩ :=
    Subtype.ext (by rw [hz]; simp)
  have h0 : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XA i ^ TD.α i}) (∏ i, TD.XA i ^ TD.α i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [e, reductionToTilt_chartAlgebra, h0, map_zero, map_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart
