import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TranslationToPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltPointOverBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOnModel
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)

universe u

namespace ProductChartLift

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_ringHom_lift_on_productChart (Vp : PerfectCompleteValuation p O) (ib : Kb →ₐ[kb] K) (β : Fin N → K) (indep : AlgebraicIndependent ib.fieldRange β)
    (Rb : Subalgebra kb Kb) (h : K) (A' : Subalgebra kb K) (hA' : A' = productChart ib β Rb h)
    (P0 : MvPolynomial (Fin N) Kb) (hP0c : ∀ d, P0.coeff d ∈ Rb)
    (hP0 : MvPolynomial.aeval β (MvPolynomial.map ib.toRingHom P0) = h)
    (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (hRb : Rb ≤ τ.R) (hle : ∀ x ∈ Rb, τ.seminorm x ≤ 1)
    (hu : τ.seminorm (MvPolynomial.constantCoeff P0) = 1) :
    ∃ φ : A' →+* O,
      (∀ (y : Kb) (hy : y ∈ Rb) (hy' : ib y ∈ A'),
        algebraMap O (FractionRing O) (φ ⟨ib y, hy'⟩) = τ.η ⟨y, hRb hy⟩) ∧
      (∀ (b : Fin N) (hb : β b ∈ A'), φ ⟨β b, hb⟩ = 0) ∧
      (∀ x : Kb, ib x ∈ localizationAt A' (RingHom.ker φ) → ∃ c₁ ∈ Rb, ∃ c₂ ∈ Rb, τ.seminorm c₂ ≠ 0 ∧ x * c₂ = c₁) := by
  classical
  subst hA'
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hvη : ∀ x (hx : x ∈ τ.R), τ.seminorm x = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm Vp (τ.η ⟨x, hx⟩) : ℝ) := fun x hx => by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm; rw [dif_pos hx]
  have hOb : ∀ x : Rb, ∃ c : O, τ.η ⟨x, hRb x.2⟩ = algebraMap O (FractionRing O) c := fun x => by
    have h1 := hle x x.2
    rw [hvη x (hRb x.2)] at h1
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ (by exact_mod_cast h1)
    exact ⟨c, hc.symm⟩
  let φb : Rb →+* O := integralResidueMap Vp Rb τ hRb hOb
  have hφb : ∀ x : Rb, algebraMap O (FractionRing O) (φb x) = τ.η ⟨x, hRb x.2⟩ := algebraMap_integralResidueMap Vp Rb τ hRb hOb
  have hφbv : ∀ x : Rb, (Vp.v (φb x) : ℝ) = τ.seminorm x := fun x => by
    rw [hvη x (hRb x.2), ← hφb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]
  have hinj := evalVarsAlgHom_injective ib β indep Rb
  let B1 := (evalVarsAlgHom ib β Rb).range
  let e := AlgEquiv.ofInjective (evalVarsAlgHom ib β Rb) hinj
  let φ1 : B1 →+* O := (φb.comp MvPolynomial.constantCoeff).comp e.symm.toAlgHom.toRingHom
  have hφ1 : ∀ Q, φ1 ⟨evalVarsAlgHom ib β Rb Q, Q, rfl⟩ = φb (MvPolynomial.constantCoeff Q) := by
    intro Q
    have h1 : (⟨evalVarsAlgHom ib β Rb Q, Q, rfl⟩ : B1) = e Q := rfl
    show φb (MvPolynomial.constantCoeff (e.symm _)) = _
    rw [h1, e.symm_apply_apply]
  obtain ⟨z1, hz1R, hz1η⟩ := exists_tiltPoint_of_ringHom Vp B1 φ1
  have hB1 : ∀ Q, evalVarsAlgHom ib β Rb Q ∈ z1.R := fun Q => by
    rw [hz1R]; exact le_localizationAt _ _ (show evalVarsAlgHom ib β Rb Q ∈ B1 from ⟨Q, rfl⟩)
  have hz1Q : ∀ f (hf : f ∈ z1.R) Q, f = evalVarsAlgHom ib β Rb Q →
      z1.η ⟨f, hf⟩ = algebraMap O (FractionRing O) (φb (MvPolynomial.constantCoeff Q)) := by
    intro f hf Q hfQ
    subst hfQ
    rw [← hφ1]; exact hz1η ⟨_, Q, rfl⟩ hf
  obtain ⟨P0', hP0'⟩ : ∃ P0' : MvPolynomial (Fin N) Rb, MvPolynomial.map Rb.val.toRingHom P0' = P0 := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 ?_
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hP0c n⟩, rfl⟩
  have hΨh : evalVarsAlgHom ib β Rb P0' = h := by rw [evalVarsAlgHom_apply, hP0', ← aeval_map_eq_evalVars, hP0]
  have hcc : ((MvPolynomial.constantCoeff P0' : Rb) : Kb) = MvPolynomial.constantCoeff P0 := by
    rw [← hP0', MvPolynomial.constantCoeff_map]; rfl
  have hh1 : (Vp.v (φb (MvPolynomial.constantCoeff P0')) : ℝ) = 1 := by rw [hφbv, hcc, hu]
  have hh0 : φb (MvPolynomial.constantCoeff P0') ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hh1; norm_num at hh1
  have hhinv : h⁻¹ ∈ z1.R := by
    rw [hz1R]
    refine Algebra.subset_adjoin (Or.inr ⟨⟨evalVarsAlgHom ib β Rb P0', P0', rfl⟩, fun hk => hh0 ?_, by show h⁻¹ = (evalVarsAlgHom ib β Rb P0')⁻¹; rw [hΨh]⟩)
    rw [← hφ1]; exact RingHom.mem_ker.1 hk
  have hPC : productChart ib β Rb h ≤ z1.R := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | hx)
    · rw [← evalVarsAlgHom_C ib β Rb ⟨y, hy⟩]; exact hB1 _
    · rw [← evalVarsAlgHom_X ib β Rb b]; exact hB1 _
    · rw [Set.mem_singleton_iff.1 hx]; exact hhinv
  have hz1k : ∀ (c : kb) (hc : algebraMap kb K c ∈ z1.R),
      z1.η ⟨algebraMap kb K c, hc⟩ = algebraMap O (FractionRing O) (φb (algebraMap kb Rb c)) := by
    intro c hc
    rw [hz1Q _ hc (algebraMap kb _ c) ((evalVarsAlgHom ib β Rb).commutes c).symm, MvPolynomial.algebraMap_apply,
      MvPolynomial.constantCoeff_C]
  have hn1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm Vp 1 = 1 := by
    rw [← map_one (algebraMap O (FractionRing O)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap, map_one]
  let T0 : Subalgebra kb K :=
    { carrier := {f | ∃ hf : f ∈ z1.R, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm Vp (z1.η ⟨f, hf⟩) ≤ 1}
      mul_mem' := by
        rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
        refine ⟨z1.R.mul_mem ha hb, ?_⟩
        have e1 : z1.η ⟨a * b, z1.R.mul_mem ha hb⟩ = z1.η ⟨a, ha⟩ * z1.η ⟨b, hb⟩ := by rw [← map_mul]; rfl
        rw [e1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_mul]; exact mul_le_one' ha1 hb1
      add_mem' := by
        rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
        refine ⟨z1.R.add_mem ha hb, ?_⟩
        have e1 : z1.η ⟨a + b, z1.R.add_mem ha hb⟩ = z1.η ⟨a, ha⟩ + z1.η ⟨b, hb⟩ := by rw [← map_add]; rfl
        rw [e1]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_add_le_max Vp _ _).trans (max_le ha1 hb1)
      one_mem' := ⟨z1.R.one_mem, by
        rw [show (⟨1, z1.R.one_mem⟩ : z1.R) = 1 from rfl, map_one, hn1]⟩
      zero_mem' := ⟨z1.R.zero_mem, by
        rw [show (⟨0, z1.R.zero_mem⟩ : z1.R) = 0 from rfl, map_zero, ← map_zero (algebraMap O (FractionRing O)),
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap, map_zero]; exact zero_le_one⟩
      algebraMap_mem' := fun c => ⟨z1.R.algebraMap_mem c, by
        rw [hz1k c, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]; exact Vp.le_one _⟩ }
  have hPCT : productChart ib β Rb h ≤ T0 := by
    refine Algebra.adjoin_le ?_
    have hQ : ∀ Q, evalVarsAlgHom ib β Rb Q ∈ T0 := fun Q => ⟨hB1 Q, by
      rw [hz1Q _ (hB1 Q) Q rfl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]; exact Vp.le_one _⟩
    rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | hx)
    · rw [← evalVarsAlgHom_C ib β Rb ⟨y, hy⟩]; exact hQ _
    · rw [← evalVarsAlgHom_X ib β Rb b]; exact hQ _
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨hhinv, le_of_eq ?_⟩
      have hhR : h ∈ z1.R := hΨh ▸ hB1 P0'
      have e1 : z1.η ⟨h⁻¹, hhinv⟩ * z1.η ⟨h, hhR⟩ = 1 := by
        rw [← map_mul, ← map_one z1.η]; congr 1; apply Subtype.ext
        show h⁻¹ * h = 1
        refine inv_mul_cancel₀ ?_
        intro h0
        have := hz1Q h hhR P0' hΨh.symm
        rw [show (⟨h, hhR⟩ : z1.R) = 0 from Subtype.ext h0, map_zero] at this
        exact hh0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [← this, map_zero]))
      have e2 := congrArg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm Vp) e1
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_mul, hn1, hz1Q h hhR P0' hΨh.symm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap] at e2
      have e3 : Vp.v (φb (MvPolynomial.constantCoeff P0')) = 1 := by exact_mod_cast hh1
      rw [e3, mul_one] at e2
      exact e2
  have hO' : ∀ x : productChart ib β Rb h, ∃ c : O, z1.η ⟨x, hPC x.2⟩ = algebraMap O (FractionRing O) c := fun x => by
    obtain ⟨hx, hx1⟩ := hPCT x.2
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ hx1
    exact ⟨c, hc.symm⟩
  let φ : productChart ib β Rb h →+* O := integralResidueMap Vp _ z1 hPC hO'
  have hφ : ∀ x : productChart ib β Rb h, algebraMap O (FractionRing O) (φ x) = z1.η ⟨x, hPC x.2⟩ :=
    algebraMap_integralResidueMap Vp _ z1 hPC hO'
  refine ⟨φ, fun y hy hy' => ?_, fun b hb => ?_, fun x hx => ?_⟩
  · rw [hφ, hz1Q _ _ (MvPolynomial.C ⟨y, hy⟩) (evalVarsAlgHom_C ib β Rb ⟨y, hy⟩).symm, MvPolynomial.constantCoeff_C, hφb]
  · apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj
    rw [hφ, hz1Q _ _ (MvPolynomial.X b) (evalVarsAlgHom_X ib β Rb b).symm, MvPolynomial.constantCoeff_X, map_zero, map_zero]
  · have hloc : localizationAt (productChart ib β Rb h) (RingHom.ker φ) ≤ z1.R := by
      refine Algebra.adjoin_le (Set.union_subset (fun y hy => hPC hy) ?_)
      rintro y ⟨b, hb, rfl⟩
      have hb0 : z1.η ⟨b, hPC b.2⟩ ≠ 0 := by
        rw [← hφ]; intro h0
        exact hb (RingHom.mem_ker.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [h0, map_zero])))
      have hU : IsUnitIn z1.R (b : K) := by
        by_contra hn; exact hb0 ((z1.ker _).2 hn)
      exact hU.2.2
    have hx1 := hloc hx
    rw [hz1R] at hx1
    obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt (RingHom.ker_isPrime φ1)).1 hx1
    obtain ⟨Qa, hQa⟩ := a.2
    obtain ⟨Qb, hQb⟩ := b.2
    have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem hb
    have hφ1b : φ1 b = φb (MvPolynomial.constantCoeff Qb) := by
      rw [← hφ1]; congr 1; exact Subtype.ext hQb.symm
    have hpoly : evalVars ib β (MvPolynomial.C x * MvPolynomial.map Rb.val.toRingHom Qb) =
        evalVars ib β (MvPolynomial.map Rb.val.toRingHom Qa) := by
      rw [map_mul, ← evalVarsAlgHom_apply, ← evalVarsAlgHom_apply]
      rw [show evalVars ib β (MvPolynomial.C x) = ib x by simp [evalVars]]
      rw [show (evalVarsAlgHom ib β Rb) Qb = (b : K) from hQb, show (evalVarsAlgHom ib β Rb) Qa = (a : K) from hQa, hab,
        div_mul_cancel₀ _ hb0]
    have h2 := congrArg MvPolynomial.constantCoeff (evalVars_injective ib β indep hpoly)
    rw [map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_map,
      MvPolynomial.constantCoeff_map] at h2
    refine ⟨_, (MvPolynomial.constantCoeff Qa).2, _, (MvPolynomial.constantCoeff Qb).2, ?_, h2⟩
    rw [← hφbv]
    intro h0
    apply hb
    rw [RingHom.mem_ker, hφ1b]
    exact Vp.eq_zero _ (by exact_mod_cast h0)

end ProductChartLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
