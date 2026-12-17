import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormChartBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter NNReal
universe u
namespace ClosedBallNormBound
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ClosedBallNormBound.CenterOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra in
theorem boundaryNormPosLtOne (k K : Type u) [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O) : BoundaryNormPosLtOne k K t Vp := by
  intro j F eqv V T r₀ c P jP τ huniq hW hL
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨-, -, -, -, -, hInv, hpow, -⟩ := hW
  obtain ⟨Rc, hRc, hcRc⟩ := exists_mem_spec_isCenter_of_isChartLift hL
  have hRcV : Rc ∈ V := c.sub hRc
  obtain ⟨g₀, hmM, hTm⟩ := hInv.2.2 Rc hRcV
  have hmR : g₀ ∈ Rc := hmM.1
  have hmP : g₀ ∈ P.R := hcRc.1 hmR
  have sb : ∀ {x f : K}, x ∈ Rc → f ∈ spanIn Rc {x} → P.seminorm f ≤ P.seminorm x := fun hx hf =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hcRc (Set.singleton_subset_iff.2 hx) _ (valuation_nonneg P _)
      (fun y hy => by rw [hy]) _ hf).2
  have hub : ∀ x ∈ {x | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ T R, x = P.seminorm f}, x ≤ P.seminorm g₀ := by
    rintro x ⟨R, hRV, hcR, f, hf, rfl⟩
    obtain rfl : R = Rc := huniq R hRV Rc hRcV hcR hcRc
    rw [hTm] at hf
    exact sb hmR hf
  have hmT : g₀ ∈ T Rc := by rw [hTm]; exact Submodule.subset_span rfl
  have hTeq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P = P.seminorm g₀ :=
    le_antisymm (csSup_le ⟨_, Rc, hRcV, hcRc, g₀, hmT, rfl⟩ hub) (le_csSup ⟨_, hub⟩ ⟨Rc, hRcV, hcRc, g₀, hmT, rfl⟩)
  rw [hTeq]
  set g : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hg
  have hpi : pullback F.X F.π Rc = spanIn Rc {g} := c.pi Rc hRc
  have hpm : pullback F.X F.π Rc = spanIn Rc {g₀ ^ r₀} := hpow Rc hRcV g₀ hTm
  have hgR : g ∈ Rc := CenterOfChartLift.le_of_mem_spec hRc (Subtype.property _)
  have ha : P.seminorm g ≤ P.seminorm (g₀ ^ r₀) := sb (pow_mem hmR r₀) (by rw [← hpm, hpi]; exact Submodule.subset_span rfl)
  have hb : P.seminorm (g₀ ^ r₀) ≤ P.seminorm g := sb hgR (by rw [← hpi, hpm]; exact Submodule.subset_span rfl)
  have hvpow : ∀ n : ℕ, P.seminorm (g₀ ^ n) = P.seminorm g₀ ^ n := by
    intro n
    induction n with
    | zero => simp [valuation_one hC P]
    | succ n ih => rw [pow_succ, valuation_mul hC P (pow_mem hmP n) hmP, ih, pow_succ]
  have e1 := UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL _ _ (UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have e2 := UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp c.C P.dist jP τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord Vp hL.2.1 P.dist i hi)
  have hPg : P.seminorm g = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by rw [← e2, ← e1]; rfl
  have hmg : P.seminorm g₀ ^ r₀ = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rw [← hvpow, ← hPg]; exact le_antisymm hb ha
  have hne : Vp.v (∏ i, τ i ^ c.C.α i) ≠ 0 := fun h => hL.2.1.2.1 (Vp.eq_zero _ h)
  have hlt : Vp.v (∏ i, τ i ^ c.C.α i) < 1 := hL.2.1.2.2
  have h0 : 0 < P.seminorm g₀ ^ r₀ := by rw [hmg]; exact_mod_cast pos_iff_ne_zero.2 hne
  have h1 : P.seminorm g₀ ^ r₀ < 1 := by rw [hmg]; exact_mod_cast hlt
  have hr : r₀ ≠ 0 := fun h => by rw [h, pow_zero] at h1; exact lt_irrefl _ h1
  exact ⟨(valuation_nonneg P g₀).lt_of_ne fun h => by rw [← h, zero_pow hr] at h0; exact lt_irrefl _ h0,
    lt_of_pow_lt_pow_left₀ r₀ zero_le_one (by rwa [one_pow])⟩
end ClosedBallNormBound
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
