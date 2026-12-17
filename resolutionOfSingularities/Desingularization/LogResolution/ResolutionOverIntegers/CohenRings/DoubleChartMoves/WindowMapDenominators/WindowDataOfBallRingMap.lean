import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.QuotientToUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UntiltTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MonomialNormAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartRestrictionCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointsFromFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.EvalToField in
theorem existsWindowDataOfMonomialBase_of_existsBallRingMap (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
      (nB l : ℕ) (SB : Type u) [CommRing SB], ExistsBallRingMap Vp nB l SB) (hP : BallPointIsOpenMoveOfMonomialBase Λ p κ red s t φ) :
    ExistsWindowDataOfMonomialBase Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs hDEN R D hIsMonomialBaseLift j₁ τ₁ hL hD
  have hS := hs.2.2.1
  have hC : UntiltFieldIsValued Vp := hs.2.2.2.2.2
  have sep := BoundaryIdealNormUnderMoves.eq_of_dominates_of_standingHypotheses hS
  obtain ⟨P₁, hP₁, hLO⟩ := LiftSpecialization.exists_untiltPoint_mem_untiltTube_isChartLift X'.F (PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hW) F₀.algebraMap_mem_boundaryIdeal X') V hS.2.2.2
    D.c j₁ τ₁ hL hD
  obtain ⟨z, hzs, hzc⟩ := LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC D.c hLO
  have hzV : z ∈ V := D.c.sub hzs
  have hcz : D.c.A ≤ z := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hzs
  have hz1 := one_notMem_pullback_of_mem_untiltTube hC X'.F hP₁ hzc
  have hcBz : ∀ a ∈ D.cB.A, algebraMap K K' a ∈ z := by
    intro a ha
    obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', e', -⟩ := D.hΦ ⟨a, ha⟩ sB hsB
    exact e' ▸ hcz a'.2
  obtain ⟨r, gen, hgen⟩ := exists_fin_generators_subalgebra D
  let f : Fin r ⊕ Fin D.c.n → K' :=
    Sum.elim (fun i => ((gen i : D.c.A) : K')) (fun i => ((D.c.xA i : D.c.A) : K'))
  have hden : ∀ j, ∃ a s : MvPolynomial (Fin l) D.cB.A,
      evalToField D s ∈ boundaryMonoid (pullback X'.F.X X'.F.π) z ∧ f j = evalToField D a / evalToField D s := by
    intro j
    have hfz : f j ∈ z := by cases j <;> exact hcz (Subtype.property _)
    obtain ⟨a, ha, s, hs', hsM, he, -⟩ := hDEN hW K K' F₀ N X' V O Vp hS D.cB z hzV hz1 hcBz (f j) hfz
    obtain ⟨x, rfl⟩ := exists_evalToField_eq_of_mem_adjoin D ha
    obtain ⟨y, rfl⟩ := exists_evalToField_eq_of_mem_adjoin D hs'
    exact ⟨x, y, hsM, he⟩
  obtain ⟨s0, hs0M, hnum⟩ := exists_common_monomial_denominator D (pullback_boundaryIdeal_subset X'.F z) f hden
  choose num hnum using hnum
  have hnumg : ∀ i, ((gen i : D.c.A) : K') * evalToField D s0 = evalToField D (num (Sum.inl i)) :=
    fun i => hnum (Sum.inl i)
  have hnumx : ∀ i, ((D.c.xA i : D.c.A) : K') * evalToField D s0 = evalToField D (num (Sum.inr i)) :=
    fun i => hnum (Sum.inr i)
  obtain ⟨⟨J', hJ'⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.c.n D.c.S D.c.C j₁
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) D.cB.n D.cB.S D.cB.C (j₁.comp D.B.L.Φ)
  obtain ⟨⟨τB, hBaseLift, hπB⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp _ _ _ _ D.cB.C D.c.C D.B.L j₁ τ₁ J' J hL hJ' hJ
  have hπ0 : Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ≠ 0 := fun h0 => hL.2.1 (Vp.eq_zero _ h0)
  obtain ⟨ρ, hρ⟩ := Vp.exists_val (Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N) (pow_pos (pos_iff_ne_zero.2 hπ0) N)
    (pow_le_one₀ (by positivity) (Vp.le_one _))
  have hDB : IsDistinguished Vp ((j₁.comp D.B.L.Φ) (D.cB.C.definingEquation p)) :=
    UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := D.cB.n) (S := D.cB.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller Vp) D.cB.C _ τB hBaseLift
  obtain ⟨ιB, h, hFF, hcc, ht⟩ := hB O Vp D.cB.n l D.cB.S D.cB.C (j₁.comp D.B.L.Φ) τB ρ hBaseLift hDB
  obtain ⟨W, ⟨JW, -, hWJ⟩, hVW⟩ := hS.2.2.2
  have hzW := hVW.1 hzV
  rw [hWJ] at hzW
  obtain ⟨R₀, hR₀, hd⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup hzW
  have hne := seminorm_ne_zero_of_mem_boundaryMonoid hC X'.F hP₁.1 hP₁.2.1 hzc hR₀ hd hs0M
  have hnn := LiftSpecialization.seminorm_nonneg hC P₁ (evalToField D s0)
  have hpos : 0 < (P₁.seminorm (evalToField D s0)).toNNReal := Real.toNNReal_pos.2 (lt_of_le_of_ne hnn hne.symm)
  obtain ⟨a0, ha0⟩ := Vp.exists_val _ hpos (Real.toNNReal_le_one.2 (hzc.2 _ hs0M.1).1)
  have hs0P : P₁.seminorm (evalToField D s0) = (Vp.v a0 : ℝ) := by rw [ha0, Real.coe_toNNReal _ hnn]
  have ha0ne : a0 ≠ 0 := fun h0 => by rw [h0, map_zero] at ha0; exact hpos.ne' ha0.symm
  have key : ∀ (ε : Fin (D.cB.n + l) → O) ψ, IsOpenUnitBallPoint Vp ε ψ → ∃ Q : UntiltPoint Vp Λ K' t, IsCenter Q z ∧
      (∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) z, Q.seminorm m = P₁.seminorm m) ∧ ∀ x, evalToField D x ∈ Q.R ∧
        ∀ G, Ideal.Quotient.mk _ G = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB _ h hFF (fun a => j₁ (D.B.v a)) x →
          Q.seminorm (evalToField D x) = (untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ G) : ℝ) := by
    intro ε ψ hψ
    obtain ⟨Q, hQξ, hmove, hQB, hQv⟩ :=
      hP hW K K' F₀ N X' V O Vp hs R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h hP₁ hLO hBaseLift hπB hρ hFF hcc ht ε ψ hψ
    obtain ⟨R', hR'V, hsg, hmono⟩ := hS.2.2.1.2 P₁ hP₁ Q hmove
    have e : R' = z := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hC sep P₁ hR'V hzV hsg.1 hzc
    rw [e] at hsg hmono
    refine ⟨Q, hsg.2.1, hmono, fun x => ?_⟩
    rw [← hQξ]
    exact evalToField_mem_support_and_seminorm_eq_untiltNorm hC D Q ιB _ h hFF (fun a => j₁ (D.B.v a)) ψ hQξ hQB hQv x
  refine ⟨⟨τB, ρ, ιB, h, s0, a0, r, gen, fun i => num (Sum.inl i), fun i => num (Sum.inr i), hBaseLift, hπB, hρ, hFF,
    hcc, ht, fun x hx => by rw [eq_zero_of_evalToField_eq_zero D x hx, map_zero], isIntegrallyClosedIn_adjoin_range_evalToField D, exists_eq_evalToField_div D, hs0M.2.1, ha0ne, ?_, hgen, hnumg, ?_, ?_⟩⟩
  · intro ε ψ hψ G hG
    obtain ⟨Q, -, hQm, hQv⟩ := key ε ψ hψ
    apply NNReal.coe_injective
    rw [← (hQv s0).2 G hG, hQm _ hs0M, hs0P]
  · intro i ε ψ hψ G hG
    obtain ⟨Q, hQz, hQm, hQv⟩ := key ε ψ hψ
    have hg : ((gen i : D.c.A) : K') ∈ z := hcz (Subtype.property _)
    rw [← NNReal.coe_le_coe, ← (hQv _).2 G hG, ← hnumg i, LiftSpecialization.seminorm_mul hC Q (hQz.1 hg) (hQz.1 hs0M.1), hQm _ hs0M, hs0P]
    exact mul_le_of_le_one_left (NNReal.coe_nonneg _) (hQz.2 _ hg).1
  · intro i hi
    refine ⟨hnumx i, fun ε ψ hψ G hG => ?_⟩
    obtain ⟨Q, hQz, hQm, hQv⟩ := key ε ψ hψ
    have htz : ((D.c.xA i : D.c.A) : K') ∈ z := hcz (Subtype.property _)
    have htP : P₁.seminorm ((D.c.xA i : D.c.A) : K') = (untiltNorm Vp P₁.ξ (j₁ (D.c.C.coord i)) : ℝ) :=
      ChartLiftNorm.seminorm_eq_untiltNorm_of_isChartLift hC hLO _ _ (D.c.hx i).symm
    rw [UntiltChartLift.untiltNorm_lift_coord Vp hL P₁.dist i hi] at htP
    have ht0 : ((D.c.xA i : D.c.A) : K') ≠ 0 := by
      intro h0
      rw [h0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_zero hC P₁] at htP
      have hτ : τ₁ i = 0 := Vp.eq_zero _ (by exact_mod_cast htP.symm)
      apply hL.2.1
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hτ, zero_pow]
      have := D.c.C.α_pos i hi
      omega
    have htM := coordinate_mem_boundaryMonoid D.c hzs hi ht0
    apply NNReal.coe_injective
    rw [← (hQv _).2 G hG, ← hnumx i, LiftSpecialization.seminorm_mul hC Q (hQz.1 htz) (hQz.1 hs0M.1), hQm _ htM, hQm _ hs0M, htP, hs0P]
    push_cast
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
