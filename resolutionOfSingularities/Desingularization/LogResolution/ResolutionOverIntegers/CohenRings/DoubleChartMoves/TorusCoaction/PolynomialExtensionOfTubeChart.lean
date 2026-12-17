import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace UniformizerNonUnit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ spec A) :
    A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.isUnit_uniformizer_of_isUnit_tiltUniformizer {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ K kb Kb) (hu : IsUnit D.πRb) : IsUnit D.πR := by
  have h1 := hu.map D.ιb
  rw [D.hπb] at h1
  obtain ⟨y, hy⟩ := h1.exists_right_inv
  obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, hw⟩ := (D.modπ 1).2 1 ⟨y0 - D.C.g * z, by
    rw [map_one, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-z, ?_⟩
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, pow_one] at *
    linear_combination -hz⟩
  exact IsUnit.of_mul_eq_one w (by rw [← pow_one D.πR]; exact hw.symm)

variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {nt : ℕ} {t : Fin nt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.not_isUnit_uniformizer (CD : TiltChart TD ek) : ¬ IsUnit CD.D.πR := by
  rintro ⟨w, hw⟩
  obtain ⟨R, hR, hR0R, hnon⟩ := CD.overR
  set t0 : KV := ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) with ht0
  have hpi0 := CD.zc.pi CD.R0 CD.R0_mem
  have ht0R0 : t0 ∈ CD.R0 := le_of_mem_spec CD.R0_mem (Subtype.prop _)
  have hnu : t0 ∈ nonUnitsIn CD.R0 := by
    refine ⟨ht0R0, fun hU => CD.R0_bd ?_⟩
    rw [hpi0]
    have : ((⟨t0⁻¹, hU.2.2⟩ : CD.R0) • t0 : KV) ∈ spanIn CD.R0 {t0} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at this
  have hnuR := hnon _ hnu
  obtain ⟨-, hsub, hpiR⟩ := TD.T.chR CD.D CD.mem
  have hcl := TD.clauses.2.2.2.2.2.2.2.2.1 R (hsub hR) CD.R0 (CD.zc.sub CD.R0_mem) hR0R hnon
  have hmem : ((CD.D.πR : CD.D.R) : TD.Kh) ∈ spanIn R {((CD.D.πR : CD.D.R) : TD.Kh)} :=
    Submodule.subset_span rfl
  rw [← hpiR R hR, hcl, hpi0] at hmem
  have hle : spanIn R (TD.ι '' spanIn CD.R0 {t0}) ⊆ spanIn R {TD.ι t0} := by
    apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have ha : TD.ι (a : KV) ∈ R := hR0R _ a.2
    have : (⟨TD.ι (a : KV), ha⟩ : R) • TD.ι t0 ∈ Submodule.span R {TD.ι t0} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul, ← map_mul] at this
    simpa [Subalgebra.smul_def] using this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hmem)
  rw [Subalgebra.smul_def, smul_eq_mul] at hc
  have hDR := le_of_mem_spec hR
  have hw' : ((CD.D.πR : CD.D.R) : TD.Kh) * ((w.inv : CD.D.R) : TD.Kh) = 1 := by
    rw [← Subalgebra.coe_mul]
    rw [show (CD.D.πR : CD.D.R) * w.inv = 1 by rw [← hw]; exact w.val_inv]
    rfl
  have hone : TD.ι t0 * ((c : TD.Kh) * ((w.inv : CD.D.R) : TD.Kh)) = 1 := by
    rw [← hw', ← hc]; ring
  refine hnuR.2 ⟨hnuR.1, left_ne_zero_of_mul_eq_one hone, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hone]
  exact R.mul_mem c.2 (hDR w.inv.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.not_isUnit_tiltUniformizer (CD : TiltChart TD ek) : ¬ IsUnit CD.D.πRb := fun h => not_isUnit_uniformizer CD (isUnit_uniformizer_of_isUnit_tiltUniformizer CD.D h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.eq_zero_of_aeval_map_eq_zero {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K) {N : ℕ}
    (β : Fin N → K) (hind : AlgebraicIndependent ib.fieldRange β) (Rb : Subalgebra kb Kb) (H : MvPolynomial (Fin N) Rb)
    (h0 : MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) H) = 0) : H = 0 := by
  let f : Rb →+* ib.fieldRange :=
    (ib.toRingHom.comp Rb.val.toRingHom).codRestrict ib.fieldRange (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (ib.toRingHom.injective (by simpa [f] using congrArg Subtype.val hxy))
  have hcomp : (algebraMap ib.fieldRange K).comp f = ib.toRingHom.comp Rb.val.toRingHom := by ext x; rfl
  rw [← hcomp, ← MvPolynomial.map_map, MvPolynomial.aeval_map_algebraMap] at h0
  have h1 : MvPolynomial.map f H = 0 := (algebraicIndependent_iff.1 hind) _ h0
  exact MvPolynomial.map_injective f hf (h1.trans (map_zero _).symm)

end UniformizerNonUnit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsPolynomialExtensionOfTubeChart {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves.ExistsPolynomialExtensionOfTubeChart Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ KY _ _ Y hp _ _ _ _ _ _ _ _ a
  refine ⟨⟨Y.ib, Y.N1, fun b => Y.β (Y.eβ.symm b).1 (Y.eβ.symm b).2, Y.indep,
    MvPolynomial.aeval (fun b => Y.β (Y.eβ.symm b).1 (Y.eβ.symm b).2)
      (MvPolynomial.map (Y.ib.toRingHom.comp (Y.L a).doubleChart.D.Rb.val.toRingHom) (Y.H a)),
    ?_, ?_, Y.A a, Y.A_eq a, Y.πA a, (Y.hπA a).1, Y.sE a, fun e x hx hq => Y.hsE a e x hq.symm⟩,
    rfl, rfl, rfl, fun e x h1 h2 => Iff.rfl⟩
  · intro h0
    have hH := UniformizerNonUnit.eq_zero_of_aeval_map_eq_zero Y.ib _ Y.indep _ (Y.H a) h0
    obtain ⟨c, hc⟩ := Y.H0 a
    rw [hH, map_zero] at hc
    exact UniformizerNonUnit.not_isUnit_tiltUniformizer (Y.L a).doubleChart (IsUnit.of_mul_eq_one (-c) (by linear_combination hc))
  · obtain ⟨c, hc⟩ := Y.H0 a
    refine ⟨(Y.H a).map (Y.L a).doubleChart.D.Rb.val.toRingHom, fun d => ?_, ?_, (c : TD.Kb), c.2, ?_⟩
    · rw [MvPolynomial.coeff_map]; exact (MvPolynomial.coeff d (Y.H a)).2
    · rw [MvPolynomial.map_map]
    · rw [MvPolynomial.constantCoeff_map, hc]; simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
