import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveNearCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.OpenBallLeadingTerms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_monomial_eq_coordinate_mul {p : ℕ} {π : IdealSheaf k L} {U : PointSpace k L} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    ∃ r ∈ c.A, ((∏ l, c.xA l ^ c.C.α l : c.A) : L) = ((c.xA i : c.A) : L) * r := by
  classical
  refine ⟨((c.xA i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, c.xA l ^ c.C.α l : c.A) : L), SetLike.coe_mem _, ?_⟩
  rw [← MulMemClass.coe_mul]
  congr 1
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (c.C.α_pos i hi)]
  exact (Finset.mul_prod_erase _ (fun l => c.xA l ^ c.C.α l) (Finset.mem_univ i)).symm
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.boundaryContainsParameters_of_frameOverBase {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {p mt : ℕ} {t : Fin mt → k}
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X'.F t := by
  intro R hR i
  rw [X'.piEq R hR]
  obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀.toEquivariantBoundaryVariety l X' R hR
  unfold pullToExtension spanIn
  apply Submodule.subset_span
  exact ⟨algebraMap k K (t i), ⟨R1, hR1, hd1, F₀.algebraMap_mem_boundaryIdeal R1 hR1 i⟩, (IsScalarTower.algebraMap_apply k K K' (t i)).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.memOpenUnitBallOfSncCenter (k : Type u) [CommRing k] [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k)
    (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u}) (hCN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NearOnChartOfNearAtCenter.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MemOpenUnitBallOfSncCenter k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N? l X' hbase J U hJ hU hsnc P Q R hPU
    hQX hRU hInUnitBall
  obtain ⟨⟨hcP, hcQ, hgeo⟩, hnear, hmono⟩ := hInUnitBall
  obtain ⟨hN1P, -, -, -, -, hN6P, -⟩ := hCy P.ξ P.dist
  obtain ⟨hN1Q, -, -, -, -, hN6Q, -⟩ := hCy Q.ξ Q.dist
  have h1 : (1 : K') ∉ pullback X'.F.X X'.F.π R := fun h => by
    have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_lt_one_of_mem_pullback hCy X'.F hcP hPU.2.2.2 1 h).2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy] at this; exact lt_irrefl _ this
  let F' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K' l p t :=
    ⟨X'.F, X'.pEq.trans F₀.pe, boundaryContainsParameters_of_frameOverBase hBase F₀ X', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase F₀.pinv X'⟩
  obtain ⟨c, hcR, -⟩ := hZ p κ red eB mt sB t φB hBlowupModel K' l F' (normalizedBlowup X'.F.X J) U R ⟨J, hJ, rfl⟩ hU hRU (hsnc R hRU) h1
  have hAR : ∀ a ∈ c.A, (a : K') ∈ R := by
    obtain ⟨q, -, e⟩ := hcR
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  have hpi := c.pi R hcR
  set xa : K' := ((∏ i, c.xA i ^ c.C.α i : c.A) : K') with hxa
  have hxa0 : xa ≠ 0 := by
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hU.1 hRU
    obtain ⟨A, hA, hRA, hAX⟩ := TubeSupremum.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR0
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, e⟩ := X'.F.idl A hA hAX
    have hf : f ∈ pullback X'.F.X X'.F.π R := by
      unfold pullback spanIn; apply Submodule.subset_span
      exact ⟨R0, hR0, hdom, by rw [e R0 hRA]; exact Submodule.subset_span hfS⟩
    change f ∈ pullback F'.X F'.π R at hf
    rw [hpi] at hf
    unfold spanIn at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hf)
    intro h0; apply hf0; rw [← ha, Subalgebra.smul_def, smul_eq_mul, h0, mul_zero]
  have hxaR : xa ∈ R := hAR _ (∏ i, c.xA i ^ c.C.α i : c.A).2
  have hnu : ¬ IsUnitIn R xa := fun hu => h1 (by
    change (1 : K') ∈ pullback F'.X F'.π R
    rw [hpi]
    unfold spanIn
    rw [SetLike.mem_coe]
    have hm := Submodule.smul_mem (Submodule.span R {xa}) (⟨xa⁻¹, hu.2.2⟩ : R)
      (Submodule.subset_span (Set.mem_singleton xa))
    rw [Subalgebra.smul_def, smul_eq_mul] at hm
    have e1 : (1 : K') = ((⟨xa⁻¹, hu.2.2⟩ : R) : K') * xa := (inv_mul_cancel₀ hu.2.1).symm
    rw [e1]; exact hm)
  have hltP : P.seminorm xa < 1 := (hcP.2 xa hxaR).2.2 hnu
  have hltQ : Q.seminorm xa < 1 := (hcQ.2 xa hxaR).2.2 hnu
  have hmon : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R := by
    intro i hi
    obtain ⟨r, hr, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_monomial_eq_coordinate_mul c hi
    refine ⟨hAR _ (c.xA i).2, fun h0 => hxa0 (by rw [hxa, e, h0, zero_mul]), ?_⟩
    intro y hy
    change y ∈ pullback F'.X F'.π R at hy
    rw [hpi] at hy
    unfold spanIn at hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hy)
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem a.2 hxaR, 1, ?_⟩
    unfold spanIn
    rw [SetLike.mem_coe, pow_one, hxa, e]
    have hmem := Submodule.smul_mem (Submodule.span R {((c.xA i : c.A) : K')})
      (⟨(a : K') * r, R.mul_mem a.2 (hAR r hr)⟩ : R) (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul] at hmem
    convert hmem using 1
    show (a : K') * (((c.xA i : c.A) : K') * r) = ((a : K') * r) * ((c.xA i : c.A) : K')
    ring
  have hAP : ∀ a ∈ c.A, (a : K') ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => ⟨hcP.1 (hAR a ha), (hcP.2 a (hAR a ha)).1⟩
  have hAQ : ∀ a ∈ c.A, (a : K') ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha => ⟨hcQ.1 (hAR a ha), (hcQ.2 a (hAR a ha)).1⟩
  have hsim := fun i (hi : i ∈ c.C.xs) => hmono _ (hmon i hi) (hAP _ (c.xA i).2).1 (hAQ _ (c.xA i).2).1
  obtain ⟨j, τ, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one hX hAC hCy c P hAP (fun i hi => by
      obtain ⟨b, -, hb, -⟩ := hsim i hi; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_pos_of_untiltFieldNorm_sub_teichmuller_lt hCy _ hb) hltP
  obtain ⟨j', τ', hl'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one hX hAC hCy c Q hAQ (fun i hi => by
      obtain ⟨b, -, -, hb⟩ := hsim i hi; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_pos_of_untiltFieldNorm_sub_teichmuller_lt hCy _ hb) hltQ
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' := hCN p O V hAC hCy _ U c R hcR P Q j j' τ τ' hl hl' hcP hcQ hnear
  refine ⟨c, j, j', τ, τ', hl, hl', hsc, ?_⟩
  simp only [↓reduceIte]
  refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.openBallIffSameLeadingTerms V c.n c.S c.C j j' τ τ' hl.2.1 hl'.2.1 hsc).2 (fun i hi => ?_)
  obtain ⟨b, hb0, hbP, hbQ⟩ := hsim i hi
  obtain ⟨hPt, ePt⟩ := hl.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
  obtain ⟨hQt, eQt⟩ := hl'.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
  refine ⟨b, hb0, ?_, ?_⟩
  · have e' : P.η ⟨((c.xA i : c.A) : K'), (hAP _ (c.xA i).2).1⟩ =
        algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j (c.C.coord i))) := ePt.symm
    rw [e', ← map_sub, ← map_sub, hN6P, hN1P] at hbP
    rw [UntiltChartLift.untiltNorm_congr_of_span_eq V (UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hl)]
    exact hbP
  · have e' : Q.η ⟨((c.xA i : c.A) : K'), (hAQ _ (c.xA i).2).1⟩ =
        algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (j' (c.C.coord i))) := eQt.symm
    rw [e', ← map_sub, ← map_sub, hN6Q, hN1Q] at hbQ
    rw [UntiltChartLift.untiltNorm_congr_of_span_eq V (UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hl')]
    exact hbQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
