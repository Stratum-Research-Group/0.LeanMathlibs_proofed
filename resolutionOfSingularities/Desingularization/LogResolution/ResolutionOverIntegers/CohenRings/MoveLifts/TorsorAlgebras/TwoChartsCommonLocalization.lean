import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnramifiedOverlapConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LocalizedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ spec A) :
    A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  exact le_localizationAt A P

theorem coord_mem_and_tiltCoord_mem (TD : TiltProductData Vp Λ kb red KV t j FV) : ∀ i, TD.coord i ∈ TD.AA ∧ TD.tiltCoord i ∈ TD.AAb :=
  fun i => ⟨(TD.XA i).2, (TD.XbA i).2⟩

theorem residueEquiv_mk_coord (TD : TiltProductData Vp Λ kb red KV t j FV) : ∀ i (a : TD.AA) (b : TD.AAb), (a : TD.Kh) = TD.coord i →
    (b : TD.Kb) = TD.tiltCoord i → TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  intro i a b ha hb
  rw [show a = TD.XA i from Subtype.ext ha, show b = TD.XbA i from Subtype.ext hb]
  exact h i

theorem isLocalizedDoubleChart (C : TiltChart TD ek) : IsLocalizedDoubleChart TD C.D C.g C.hb := ⟨C.mem, C.g_ne, C.hR, C.hb_ne, C.hRb, C.hκ⟩

structure TwoChartsAtPoint (C₁ C₂ : TiltChart TD ek) (R : Subalgebra kb TD.Kb) (T : R) : Prop where
  h1 : R ∈ spec C₁.D.Rb
  h2 : R ∈ spec C₂.D.Rb
  hγ : ∃ γ : Fin TD.r → ℕ, (∀ i, γ i ≤ TD.α i) ∧ (T : TD.Kb) = ∏ i, TD.tiltCoord i ^ γ i

variable {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

theorem TwoChartsAtPoint.tiltAffineRing_left_le (H : TwoChartsAtPoint C₁ C₂ R T) : C₁.D.Rb ≤ R := le_of_mem_spec H.h1
theorem TwoChartsAtPoint.tiltAffineRing_right_le (H : TwoChartsAtPoint C₁ C₂ R T) : C₂.D.Rb ≤ R := le_of_mem_spec H.h2
theorem TwoChartsAtPoint.tiltChartAlgebra_le (H : TwoChartsAtPoint C₁ C₂ R T) : TD.AAb ≤ R := (le_of_eq_away C₁.hRb).trans H.tiltAffineRing_left_le

theorem TwoChartsAtPoint.mem_span_of_eq_prod_tiltCoord_pow (H : TwoChartsAtPoint C₁ C₂ R T) (b : R) (hb : (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i) :
    b ∈ Ideal.span {T} := by
  obtain ⟨γ, hγ, hT⟩ := H.hγ
  have hm : ∏ i, TD.tiltCoord i ^ (TD.α i - γ i) ∈ R :=
    prod_mem (fun i _ => pow_mem (H.tiltChartAlgebra_le (coord_mem_and_tiltCoord_mem TD i).2) _)
  refine Ideal.mem_span_singleton'.2 ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  simp only [MulMemClass.coe_mul]
  rw [hb, hT, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hγ i)])

noncomputable def tiltQuotientToQuotient (H : TwoChartsAtPoint C₁ C₂ R T) :
    (TD.AAb ⧸ Ideal.span {∏ i, TD.XbA i ^ TD.α i}) →+* R ⧸ Ideal.span {T} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Subalgebra.inclusion H.tiltChartAlgebra_le).toRingHom) (by
    intro b hb'
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.2 ?_) hb'
    rintro b rfl
    simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (H.mem_span_of_eq_prod_tiltCoord_pow _ (by simp)))

theorem tiltQuotientToQuotient_mk (H : TwoChartsAtPoint C₁ C₂ R T) (b : TD.AAb) :
    tiltQuotientToQuotient H (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (Subalgebra.inclusion H.tiltChartAlgebra_le b) := rfl

noncomputable def chartAlgebraToQuotient (H : TwoChartsAtPoint C₁ C₂ R T) : TD.AA →+* R ⧸ Ideal.span {T} :=
  (tiltQuotientToQuotient H).comp (TD.residueEquiv.toRingHom.comp (Ideal.Quotient.mk _))

theorem chartAlgebraToQuotient_apply_of_residueEquiv (H : TwoChartsAtPoint C₁ C₂ R T) (a : TD.AA) (b : TD.AAb)
    (hab : TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) :
    chartAlgebraToQuotient H a = Ideal.Quotient.mk _ (Subalgebra.inclusion H.tiltChartAlgebra_le b) := by
  change tiltQuotientToQuotient H (TD.residueEquiv (Ideal.Quotient.mk _ a)) = _
  rw [hab, tiltQuotientToQuotient_mk]

theorem isUnit_tiltDenominator_of_mem {C : TiltChart TD ek} (hC : C.D.Rb ≤ R) (h : (C.hb : TD.Kb) ∈ R) : IsUnit (⟨_, h⟩ : R) := by
  have hinv : (C.hb : TD.Kb)⁻¹ ∈ R := hC (by rw [C.hRb]; exact inv_mem_adjoinInverse _ _)
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ C.hb_ne)⟩

theorem isUnit_chartAlgebraToQuotient_denominator (H : TwoChartsAtPoint C₁ C₂ R T) {C : TiltChart TD ek} (hC : C.D.Rb ≤ R) : IsUnit (chartAlgebraToQuotient H C.g) := by
  rw [chartAlgebraToQuotient_apply_of_residueEquiv H _ _ C.hκ]
  exact (isUnit_tiltDenominator_of_mem hC _).map _

noncomputable abbrev commonLocalization (C₁ C₂ : TiltChart TD ek) : Subalgebra Λ TD.Kh :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AA (((C₁.g * C₂.g : TD.AA)) : TD.Kh)

theorem denominator_mul_denominator_ne_zero (C₁ C₂ : TiltChart TD ek) : (((C₁.g * C₂.g : TD.AA)) : TD.Kh) ≠ 0 := by
  rw [MulMemClass.coe_mul]; exact mul_ne_zero C₁.g_ne C₂.g_ne

theorem affineRing_left_le_commonLocalization (C₁ C₂ : TiltChart TD ek) : C₁.D.R ≤ commonLocalization C₁ C₂ := by
  rw [C₁.hR, commonLocalization, MulMemClass.coe_mul]
  exact adjoinInverse_le_adjoinInverse_mul_of_mem_right C₂.g.2 (by rw [← MulMemClass.coe_mul]; exact denominator_mul_denominator_ne_zero C₁ C₂)

theorem affineRing_right_le_commonLocalization (C₁ C₂ : TiltChart TD ek) : C₂.D.R ≤ commonLocalization C₁ C₂ := by
  rw [C₂.hR, commonLocalization, MulMemClass.coe_mul]
  exact adjoinInverse_le_adjoinInverse_mul_of_mem_left C₁.g.2 (by rw [← MulMemClass.coe_mul]; exact denominator_mul_denominator_ne_zero C₁ C₂)

theorem chartAlgebra_le_commonLocalization (C₁ C₂ : TiltChart TD ek) : TD.AA ≤ commonLocalization C₁ C₂ := le_adjoinInverse _ _

noncomputable def awayProductToQuotient (H : TwoChartsAtPoint C₁ C₂ R T) : commonLocalization C₁ C₂ →+* R ⧸ Ideal.span {T} :=
  liftAdjoinInverse (denominator_mul_denominator_ne_zero C₁ C₂) rfl (chartAlgebraToQuotient H) (by rw [map_mul]; exact (isUnit_chartAlgebraToQuotient_denominator H H.tiltAffineRing_left_le).mul (isUnit_chartAlgebraToQuotient_denominator H H.tiltAffineRing_right_le))

theorem awayProductToQuotient_chartAlgebra (H : TwoChartsAtPoint C₁ C₂ R T) (a : TD.AA) : awayProductToQuotient H ⟨a, chartAlgebra_le_commonLocalization C₁ C₂ a.2⟩ = chartAlgebraToQuotient H a :=
  awayLift_inclusion (denominator_mul_denominator_ne_zero C₁ C₂) rfl (chartAlgebraToQuotient H) _ a

theorem awayProductToQuotient_of_correspondModUniformizer (H : TwoChartsAtPoint C₁ C₂ R T) (g₀ : TD.AA) (hb₀ : TD.AAb)
    (hκ₀ : TD.residueEquiv (Ideal.Quotient.mk _ g₀) = Ideal.Quotient.mk _ hb₀) (hu : IsUnit (Subalgebra.inclusion H.tiltChartAlgebra_le hb₀))
    (x : TD.Kh) (hx : x ∈ commonLocalization C₁ C₂) (xb : TD.Kb) (hxb : xb ∈ R) (h : CorrespondModUniformizer TD g₀ hb₀ x xb) :
    awayProductToQuotient H ⟨x, hx⟩ = Ideal.Quotient.mk _ ⟨xb, hxb⟩ := by
  obtain ⟨m, a, b, hxa, hxbb, hab⟩ := h
  have e1 : awayProductToQuotient H ⟨x, hx⟩ * awayProductToQuotient H ⟨g₀, chartAlgebra_le_commonLocalization C₁ C₂ g₀.2⟩ ^ m = awayProductToQuotient H ⟨a, chartAlgebra_le_commonLocalization C₁ C₂ a.2⟩ := by
    rw [← map_pow, ← map_mul]; congr 1; exact Subtype.ext (by push_cast; exact hxa)
  rw [awayProductToQuotient_chartAlgebra, awayProductToQuotient_chartAlgebra, chartAlgebraToQuotient_apply_of_residueEquiv H _ _ hκ₀, chartAlgebraToQuotient_apply_of_residueEquiv H _ _ hab] at e1
  have e2 : Subalgebra.inclusion H.tiltChartAlgebra_le b = ⟨xb, hxb⟩ * Subalgebra.inclusion H.tiltChartAlgebra_le hb₀ ^ m :=
    Subtype.ext (by push_cast; exact hxbb.symm)
  rw [e2, map_mul, map_pow] at e1
  exact ((hu.map (Ideal.Quotient.mk (Ideal.span {T}))).pow m).mul_left_inj.1 e1

theorem isUnit_inclusion_tiltDenominator (H : TwoChartsAtPoint C₁ C₂ R T) {C : TiltChart TD ek} (hC : C.D.Rb ≤ R) :
    IsUnit (Subalgebra.inclusion H.tiltChartAlgebra_le C.hb) := isUnit_tiltDenominator_of_mem hC _

noncomputable def tiltQuotientToResidueQuotient (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) :
    C.D.Rb ⧸ Ideal.span {C.D.πRb} →+* R ⧸ Ideal.span {T} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Subalgebra.inclusion hC).toRingHom) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (H.mem_span_of_eq_prod_tiltCoord_pow (Subalgebra.inclusion hC C.D.πRb) (coe_tiltBoundary_eq_monomial C.mem)), mul_zero])

theorem tiltQuotientToResidueQuotient_mk (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (x : C.D.Rb) :
    tiltQuotientToResidueQuotient H C hC (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Subalgebra.inclusion hC x) := rfl

noncomputable def torsorAlgebraToResidueQuotient (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) :
    TorsorAlgebra p C.zc.C C.P.J C.P.numUnmatched →+* R ⧸ Ideal.span {T} := (tiltQuotientToResidueQuotient H C hC).comp C.q

theorem embedding_mem_affineRing (C : TiltChart TD ek) (a : C.zc.A) : TD.ι (a : KV) ∈ C.D.R := by
  have h1 : TD.ι (a : KV) ∈ C.P.B₀ := by
    rw [C.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  have h2 : TD.ι (a : KV) ∈ (C.D.R : Subalgebra Λ TD.Kh) := by
    rw [C.P.hR]; exact Algebra.subset_adjoin (Or.inl h1)
  exact h2

theorem torsorAlgebraToResidueQuotient_ofSubalgebra (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (hle : C.D.R ≤ commonLocalization C₁ C₂) (s : C.zc.A) :
    torsorAlgebraToResidueQuotient H C hC (ofChartAlgebra p C.zc C.P.J C.P.numUnmatched s) = awayProductToQuotient H ⟨_, hle (embedding_mem_affineRing C s)⟩ := by
  obtain ⟨xb, hxb⟩ := exists_tiltCounterpart (isLocalizedDoubleChart C) ⟨_, embedding_mem_affineRing C s⟩
  rw [torsorAlgebraToResidueQuotient, RingHom.comp_apply, C.q_S s xb hxb, tiltQuotientToResidueQuotient_mk]
  exact (awayProductToQuotient_of_correspondModUniformizer H C.g C.hb C.hκ (isUnit_inclusion_tiltDenominator H hC) _ _ _ (hC xb.2) hxb).symm

theorem torsorAlgebraToResidueQuotient_matched (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (hle : C.D.R ≤ commonLocalization C₁ C₂) (i : Fin TD.r)
    (hi : i ∈ C.P.I) :
    torsorAlgebraToResidueQuotient H C hC (torsorVar p C.zc.C C.P.J C.P.numUnmatched (Sum.inl (C.P.μ ⟨i, hi⟩))) = awayProductToQuotient H ⟨_, hle (C.P.lam i).2⟩ := by
  obtain ⟨xb, hxb⟩ := exists_tiltCounterpart (isLocalizedDoubleChart C) (C.P.lam i)
  rw [torsorAlgebraToResidueQuotient, RingHom.comp_apply, C.q_lam i hi xb hxb, tiltQuotientToResidueQuotient_mk]
  exact (awayProductToQuotient_of_correspondModUniformizer H C.g C.hb C.hκ (isUnit_inclusion_tiltDenominator H hC) _ _ _ (hC xb.2) hxb).symm

theorem awayProductToQuotient_coord (H : TwoChartsAtPoint C₁ C₂ R T) (i : Fin TD.r) (h : TD.coord i ∈ commonLocalization C₁ C₂) :
    awayProductToQuotient H ⟨_, h⟩ = Ideal.Quotient.mk _ ⟨TD.tiltCoord i, H.tiltChartAlgebra_le (coord_mem_and_tiltCoord_mem TD i).2⟩ := by
  have := awayProductToQuotient_chartAlgebra H ⟨_, (coord_mem_and_tiltCoord_mem TD i).1⟩
  rw [chartAlgebraToQuotient_apply_of_residueEquiv H _ ⟨_, (coord_mem_and_tiltCoord_mem TD i).2⟩ (residueEquiv_mk_coord TD i _ _ rfl rfl)] at this
  exact this

theorem torsorAlgebraToResidueQuotient_unmatched (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (i : Fin TD.r) (hi : i ∉ C.P.I) :
    torsorAlgebraToResidueQuotient H C hC (torsorVar p C.zc.C C.P.J C.P.numUnmatched (Sum.inr (Fintype.equivFin _ ⟨i, hi⟩))) =
      awayProductToQuotient H ⟨_, chartAlgebra_le_commonLocalization C₁ C₂ (coord_mem_and_tiltCoord_mem TD i).1⟩ := by
  have hm : TD.tiltCoord i ∈ C.D.Rb := le_of_eq_away C.hRb (coord_mem_and_tiltCoord_mem TD i).2
  rw [torsorAlgebraToResidueQuotient, RingHom.comp_apply, C.q_X i hi ⟨_, hm⟩ rfl, tiltQuotientToResidueQuotient_mk, awayProductToQuotient_coord]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
