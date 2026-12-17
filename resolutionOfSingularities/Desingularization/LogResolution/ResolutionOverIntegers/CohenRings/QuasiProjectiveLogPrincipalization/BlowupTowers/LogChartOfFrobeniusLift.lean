import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BoundaryUntiltPointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupBallShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)

universe u

namespace LiftValuation

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ}

theorem exists_monomial_eq_logCoordinate_mul {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    ∃ y ∈ c.A, (((∏ l, c.xA l ^ c.C.α l : c.A)) : K) = ((c.xA i : c.A) : K) * y := by
  refine ⟨((c.xA i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, c.xA l ^ c.C.α l : c.A) : K), Subtype.prop _, ?_⟩
  have h : (∏ l, c.xA l ^ c.C.α l) = c.xA i * (c.xA i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, c.xA l ^ c.C.α l) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc, ← pow_succ']
    congr 2
    have := c.C.α_pos i hi
    omega
  rw [h, Subalgebra.coe_mul]
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem valuation_generator_pos [FaithfulSMul Λ K] (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {P : UntiltPoint Vp Λ K t} {R' R0 : Subalgebra Λ K}
    (hc : IsCenter P R') (hR0X : R0 ∈ F.X) (hdom : Dominates R' R0) (hPX : P.R ∈ F.X) (hP1 : (1 : K) ∈ F.π P.R)
    (hw : ∀ x y, x ∈ P.R → y ∈ P.R → P.seminorm (x * y) = P.seminorm x * P.seminorm y) (hv1 : P.seminorm 1 = 1) (hnn : ∀ x, 0 ≤ P.seminorm x)
    {mm : K} (hpi : pullback F.X F.π R' = spanIn R' {mm}) (hmR : mm ∈ R') : 0 < P.seminorm mm := by
  have hR0P : R0 ≤ P.R := hdom.1.trans hc.1
  have hπP : F.π P.R = spanIn P.R (F.π R0) := hI.gen F.var F.idl hR0X hPX hR0P
  have hsub : F.π R0 ⊆ spanIn R' {mm} := by
    rw [← hpi]; intro f hf; exact Submodule.subset_span ⟨R0, hR0X, hdom, hf⟩
  have hspP : spanIn P.R (F.π R0) ⊆ spanIn P.R {mm} := by
    intro y hy
    refine (Submodule.span_le.2 (fun f hf => ?_)) (show y ∈ Submodule.span P.R (F.π R0) from hy)
    obtain ⟨e, he, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.1 (hsub hf)
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨e, hc.1 he, rfl⟩
  obtain ⟨e, heP, he1⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.1 (hspP (hπP ▸ hP1))
  have hmul : P.seminorm (e * mm) = P.seminorm e * P.seminorm mm := hw e mm heP (hc.1 hmR)
  rw [← he1, hv1] at hmul
  rcases (hnn mm).lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h, mul_zero] at hmul; exact one_ne_zero hmul
end
end LiftValuation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation in
theorem logChart_of_frobeniusLiftBase {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
    {t : Fin m → Λ} {φ : Λ →+* Λ} {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFp : F.p = p) (hsc : BoundaryContainsParameters F t)
    (hZ : ExistsZariskiChartAt Λ) (hLL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsLogLiftAtBoundaryPoint Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red s t φ) : ExistsLogLiftChartPair Vp t F := by
  subst hFp
  intro hAC hCy V V' I hMW hS _hI hO hS' P hP c' j' τ' hChartLiftP
  obtain ⟨W, hW, hVW⟩ := hMW
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase F.p κ Λ red e m s t φ hB)) hB
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hA'1 : c'.A ≤ w.R := fun a ha => (hChartLiftP.1 a ha).1
  have hA'2 : ∀ f ∈ c'.A, w.v f ≤ 1 := fun f hf => (hChartLiftP.1 f hf).2
  obtain ⟨R', hR'sp, hcR'⟩ := hPt.cen_ex hA'1 hA'2
  have hcu : IsCenter P R' := hcR'
  have hR'V' : R' ∈ V' := c'.sub hR'sp
  obtain ⟨R, hRV, -, -, -, -, -, -, hD⟩ := hO.1 hR'V'
  have hwπ : idealNorm F.X F.π w < 1 := hP.2
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.lt_one_of_mem_pullback_of_idealNorm_lt_one F w hwπ hcR'
  have h1R' : (1 : K) ∉ frameBoundaryIdeal F R' := fun h => by
    have := hlt 1 h; rw [w.one] at this; exact lt_irrefl _ this
  have h1R : (1 : K) ∉ frameBoundaryIdeal F R := fun h => h1R' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_pullback_of_dominates hD h)
  obtain ⟨c, hRc, -⟩ := hZ F.p κ red e m s t φ hB K j F W V R rfl hsc hVW hRV
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_dominates_of_isStrictNormalCrossingsPrincipal F (hS R hRV)) (hS R hRV) h1R
  obtain ⟨Ov, hOv, hOd⟩ := hPt.cen_val w
  have hsep : ∀ R0 ∈ F.X, ∀ R0' ∈ F.X, Dominates R' R0 → Dominates R' R0' → R0 = R0' :=
    fun R0 h0 R0' h0' hd hd' => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.eq_of_dominates_of_exists_valuationSubring F.var ⟨Ov, hOv, hOd R' hcR'⟩ h0 h0' hd hd'
  have hpullsub : frameBoundaryIdeal F R' ⊆ spanIn R' (frameBoundaryIdeal F R) :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.pullback_subset_spanIn_pullback hsep hD (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hW (hVW.1 hRV))
  have hcAR' : c.A ≤ R' := le_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hRc) hD.1
  have hpiR'sub : frameBoundaryIdeal F R' ⊆ spanIn R' {(((∏ i, c.xA i ^ c.C.α i : c.A)) : K)} := by
    refine hpullsub.trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_subset_spanIn ?_)
    intro f hf
    change f ∈ pullback F.X F.π R at hf
    rw [c.pi R hRc] at hf; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.spanIn_mono_left hD.1 _ hf
  obtain ⟨⟨hPX, hP1, -, -⟩, -⟩ := hP
  obtain ⟨R0, hR0X, hdom0⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_dominates_of_isStrictNormalCrossingsPrincipal F (hS' R' hR'V')
  have hx'pos : 0 < P.seminorm (((∏ i, c'.xA i ^ c'.C.α i : c'.A)) : K) :=
    valuation_generator_pos hI F hcu hR0X hdom0 hPX hP1 (fun x y hx hy => w.mul x hx y hy) w.one w.nonneg
      (c'.pi R' hR'sp) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR'sp (Subtype.prop _))
  have hx'mem : (((∏ i, c'.xA i ^ c'.C.α i : c'.A)) : K) ∈ frameBoundaryIdeal F R' := by
    rw [c'.pi R' hR'sp]; exact Submodule.subset_span rfl
  have hv0 : P.seminorm 0 = 0 := (w.supp 0 (w.R.zero_mem)).2 (fun h => h.2.1 rfl)
  have hmon : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (u : K), u ∈ R' ∧ IsUnitIn R' u ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * u := by
    intro i hi
    obtain ⟨y, hyA, hxy⟩ := exists_monomial_eq_logCoordinate_mul c hi
    have hxiR' : ((c.xA i : c.A) : K) ∈ R' := hcAR' (c.xA i).2
    have hsub : frameBoundaryIdeal F R' ⊆ spanIn R' {((c.xA i : c.A) : K)} :=
      hpiR'sub.trans (by rw [hxy]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_singleton_mul_subset (hcAR' hyA))
    have hxi0 : ((c.xA i : c.A) : K) ≠ 0 := by
      intro h0
      obtain ⟨r, -, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton (hsub hx'mem)
      rw [h0, mul_zero] at hr
      rw [hr, hv0] at hx'pos; exact lt_irrefl _ hx'pos
    have hmono : ((c.xA i : c.A) : K) ∈ boundaryMonoid (frameBoundaryIdeal F) R' :=
      ⟨hxiR', hxi0, fun f hf => ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hxiR') (hsub hf), 1,
        by rw [pow_one]; exact hsub hf⟩⟩
    exact hCM hB K (frameBoundaryIdeal F) V' c' R' hR'sp h1R' _ hmono
  obtain ⟨c'', L, hAle, hR''sp, hσ⟩ := hLL K j F V V' c c' R R' hRc hR'sp hD.1
    (fun x hx _ hu => by by_contra hn; exact (hD.2 ⟨hx, hn⟩).2 hu) hcAR' h1R' hmon
  have hpi'' : pullback F.X F.π R' = spanIn R' {(((∏ i, c''.xA i ^ c''.C.α i : c''.A)) : K)} := c''.pi R' hR''sp
  have hm''R : (((∏ i, c''.xA i ^ c''.C.α i : c''.A)) : K) ∈ R' :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR''sp (Subtype.prop _)
  have hpos'' := valuation_generator_pos hI F hcu hR0X hdom0 hPX hP1 (fun x y hx hy => w.mul x hx y hy) w.one w.nonneg hpi'' hm''R
  have hlt'' : P.seminorm (((∏ i, c''.xA i ^ c''.C.α i : c''.A)) : K) < 1 := (hcu.2 _ hm''R).2.2 fun hu => h1R' (by
    show (1 : K) ∈ pullback F.X F.π R'
    rw [hpi'']
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨_, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩)
  obtain ⟨j'', τ'', hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.exists_isChartLift_of_pos_of_lt_one hX hAC hCy c'' P R' hcu hR''sp hpos'' hlt''
  exact ⟨c, c'', L, j'', τ'', hAle, hσ, hl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
