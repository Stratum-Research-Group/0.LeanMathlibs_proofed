import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LocalizedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb} {g : TD.AA} {hb : TD.AAb}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.exists_embedding_monomial_eq_mul_coordMonomial (H : IsLocalizedDoubleChart TD D g hb) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X)
    (hA : ∀ a ∈ zc.A, TD.ι a ∈ D.R) :
    ∃ c ∈ D.R, TD.ι ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : KV) = c * ∏ i, TD.coord i ^ TD.α i := by
  obtain ⟨-, -, -, -, -, -, h6, -, h8, -, -, -, -, h15, -⟩ := TD.clauses
  obtain ⟨c, hc, e⟩ := exists_mul_eq_of_forall_localizationAt (A := TD.AA) H.hg
    (y := TD.ι ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : KV)) (w := ∏ i, TD.coord i ^ TD.α i) (by
    intro P hP hgP
    have hle : D.R ≤ localizationAt TD.AA P := by
      rw [H.affineRing_eq_away]
      refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · exact le_localizationAt _ P hx
      · rw [Set.mem_singleton_iff.1 hx]; exact inv_mem_localizationAt hgP
    obtain ⟨R₀, hR₀, dom, nonu⟩ := exists_mem_spec_dominated_by_localizationAt zc.A TD.ι hP (fun a ha => hle (hA a ha))
    have hR : localizationAt TD.AA P ∈ TD.T.F.X := by rw [h15]; exact ⟨P, hP, rfl⟩
    have hmem : TD.ι ((∏ i, zc.xA i ^ zc.C.α i : zc.A) : KV) ∈
        pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA P) := by
      rw [h8 _ hR R₀ (zc.sub hR₀) dom nonu]
      apply Submodule.subset_span
      refine ⟨_, ?_, rfl⟩
      rw [zc.pi R₀ hR₀]
      exact Submodule.subset_span rfl
    rw [h6 _ hR] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show _ ∈ Submodule.span _ _ from hmem)
    exact ⟨c, c.2, by rw [← hc, Subalgebra.smul_def]; rfl⟩)
  exact ⟨c, H.affineRing_eq_away ▸ hc, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.coordMonomial_mem_affineRing (H : IsLocalizedDoubleChart TD D g hb) : ∏ i, TD.coord i ^ TD.α i ∈ D.R :=
  le_of_eq_away H.affineRing_eq_away (prod_mem (fun i _ => pow_mem (TD.XA i).2 _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.mem_span_monomial_of_reductionModPMonomial_eq_zero {K : Type u} [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    {r : c.A} (h : reductionModPMonomial c r = 0) : r ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(p : c.S), ∏ i, c.C.coord i ^ c.C.α i}) z) = 0 := by
    rw [← h, reductionModPMonomial, RingHom.comp_apply, ← hz]; rfl
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h1
  obtain ⟨u, v, huv⟩ := h1
  have h2 := (c.fch.modπ 1).2 r ⟨u * c.C.g + v, ?_⟩
  · simpa using h2
  · rw [← hz, ← huv, pow_one, Ideal.Quotient.eq]
    have e : u * (p : c.S) + v * ∏ i, c.C.coord i ^ c.C.α i - c.C.monomial * (u * c.C.g + v) = u * c.C.definingEquation p := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

section
variable {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.mem_affineRing_of_mem_base (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) : ∀ z ∈ P.B₀, z ∈ D.R := fun z hz => by
  rw [P.hR]; exact Algebra.subset_adjoin (Or.inl hz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.embedding_mem_base (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (a : KV) (ha : a ∈ zc.A) : TD.ι a ∈ P.B₀ := by
  rw [P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.chartSubalgebraToRing (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) : zc.A →+* D.R :=
  (TD.ι.toRingHom.comp zc.A.val.toRingHom).codRestrict D.R (fun a => mem_affineRing_of_mem_base P _ (embedding_mem_base P _ a.2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.coe_chartToAffineRing (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (a : zc.A) : ((chartSubalgebraToRing P a : D.R) : TD.Kh) = TD.ι (a : KV) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.quotientPMonomialToQuotient (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) :
    QuotientPMonomial p zc.C →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  (reductionModPMonomial zc).liftOfSurjective (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ReductionSurjectivity.reduction_surjective zc) ⟨(ringToTiltQuotient H).comp (chartSubalgebraToRing P), by
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (mem_span_monomial_of_reductionModPMonomial_eq_zero zc ha)
    obtain ⟨c, hc, e⟩ := exists_embedding_monomial_eq_mul_coordMonomial H zc (fun a ha => mem_affineRing_of_mem_base P _ (embedding_mem_base P a ha))
    have e' : chartSubalgebraToRing P (∏ i, zc.xA i ^ zc.C.α i) = ⟨c, hc⟩ * ⟨_, coordMonomial_mem_affineRing H⟩ := Subtype.ext e
    rw [RingHom.mem_ker, map_mul, RingHom.comp_apply _ _ (∏ i, zc.xA i ^ zc.C.α i), e', map_mul,
      reductionToTilt_coordMonomial H ⟨_, coordMonomial_mem_affineRing H⟩ rfl, mul_zero, mul_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.quotientPMonomialToQuotient_reductionModPMonomial (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (a : zc.A) :
    quotientPMonomialToQuotient H P (reductionModPMonomial zc a) = ringToTiltQuotient H (chartSubalgebraToRing P a) := RingHom.liftOfSurjective_comp_apply _ _ _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.coordInRing (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (i : {i : Fin TD.r // i ∉ P.I}) : D.R :=
  Classical.choose (P.unitX i.1 i.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.unmatchedCoord_spec (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (i : {i : Fin TD.r // i ∉ P.I}) :
    ((coordInRing P i : D.R) : TD.Kh) = TD.coord i.1 ∧ IsUnit (coordInRing P i) :=
  Classical.choose_spec (P.unitX i.1 i.2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.torsorVariableImage (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) :
    ↥P.J ⊕ Fin P.numUnmatched → D.Rb ⧸ Ideal.span {D.πRb} :=
  Sum.elim (fun l => ringToTiltQuotient H (P.lam (P.μ.symm l).1))
    (fun e => ringToTiltQuotient H (coordInRing P ((Fintype.equivFin {i : Fin TD.r // i ∉ P.I}).symm e)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.isUnit_varImage (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (v : ↥P.J ⊕ Fin P.numUnmatched) :
    IsUnit (torsorVariableImage H P v) := by
  rcases v with l | e
  · exact ((P.hlam _ (P.μ.symm l).2).1).map _
  · exact (unmatchedCoord_spec P _).2.map _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.evalTorsorPolynomial (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) :
    MvPolynomial (↥P.J ⊕ Fin P.numUnmatched) (QuotientPMonomial p zc.C) →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  MvPolynomial.eval₂Hom (quotientPMonomialToQuotient H P) (torsorVariableImage H P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.polynomialToQuotient_X (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    (v : ↥P.J ⊕ Fin P.numUnmatched) : evalTorsorPolynomial H P (MvPolynomial.X v) = torsorVariableImage H P v :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.polynomialToQuotient_C (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    (x : QuotientPMonomial p zc.C) : evalTorsorPolynomial H P (MvPolynomial.C x) = quotientPMonomialToQuotient H P x :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.isUnit_polynomialToQuotient_torsorDenominator (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) :
    IsUnit (evalTorsorPolynomial H P (torsorDenominator p zc.C P.J P.numUnmatched)) := by
  have e : torsorDenominator p zc.C P.J P.numUnmatched = (∏ i : ↥P.J, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin P.numUnmatched, MvPolynomial.X (Sum.inr e) :=
    rfl
  rw [e, map_mul, map_prod, map_prod]
  refine (IsUnit.prod_univ_iff.2 (fun i => ?_)).mul (IsUnit.prod_univ_iff.2 (fun i => ?_))
  · rw [polynomialToQuotient_X]; exact isUnit_varImage H P _
  · rw [polynomialToQuotient_X]; exact isUnit_varImage H P _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.torsorAlgebraToQuotient (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) :
    TorsorAlgebra p zc.C P.J P.numUnmatched →+* D.Rb ⧸ Ideal.span {D.πRb} :=
  IsLocalization.Away.lift (torsorDenominator p zc.C P.J P.numUnmatched) (isUnit_polynomialToQuotient_torsorDenominator H P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.torsorAlgebraToQuotient_algebraMap (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (f : MvPolynomial (↥P.J ⊕ Fin P.numUnmatched) (QuotientPMonomial p zc.C)) :
    torsorAlgebraToQuotient H P (algebraMap _ (TorsorAlgebra p zc.C P.J P.numUnmatched) f) = evalTorsorPolynomial H P f :=
  IsLocalization.Away.lift_eq _ _ f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.torsorAlgebraToQuotient_ofChartAlgebra (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (s : zc.A) :
    torsorAlgebraToQuotient H P (ofChartAlgebra p zc P.J P.numUnmatched s) = ringToTiltQuotient H (chartSubalgebraToRing P s) := by
  rw [ofChartAlgebra, torsorAlgebraToQuotient_algebraMap, polynomialToQuotient_C, quotientPMonomialToQuotient_reductionModPMonomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.torsorAlgebraToQuotient_torsorVar (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    (v : ↥P.J ⊕ Fin P.numUnmatched) : torsorAlgebraToQuotient H P (torsorVar p zc.C P.J P.numUnmatched v) = torsorVariableImage H P v := by
  rw [torsorVar, torsorAlgebraToQuotient_algebraMap, polynomialToQuotient_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.isUnit_torsorVar (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (v : ↥P.J ⊕ Fin P.numUnmatched) :
    IsUnit (torsorVar p zc.C P.J P.numUnmatched v) := by
  have hd : (MvPolynomial.X v : MvPolynomial (↥P.J ⊕ Fin P.numUnmatched) (QuotientPMonomial p zc.C)) ∣ torsorDenominator p zc.C P.J P.numUnmatched := by
    rcases v with l | e
    · exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
    · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun e => MvPolynomial.X (Sum.inr e)) (Finset.mem_univ e)) _
  exact isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart
