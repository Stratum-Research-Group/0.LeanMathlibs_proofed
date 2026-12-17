import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltPointInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltIdealNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem untiltIdealNorm_nonneg (W : PointSpace Λ K) (J : IdealSheaf Λ K) (Q : UntiltPoint Vp Λ K t) : 0 ≤ untiltIdealNorm W J Q := by
  apply Real.sSup_nonneg
  rintro x ⟨R, -, -, f, -, rfl⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg Q f

theorem untiltIdealNorm_le_one (W : PointSpace Λ K) (J : IdealSheaf Λ K) (hsub : ∀ R ∈ W, J R ⊆ R) (Q : UntiltPoint Vp Λ K t) :
    untiltIdealNorm W J Q ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro x ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (hsub R hR hf)).1

theorem seminorm_zero (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) : P.seminorm 0 = 0 := by
  have h := seminorm_eq_untiltFieldNorm_eval P (0 : P.R)
  rw [map_zero, ((hCy _ P.dist).2.2.2.2.1 0).2 rfl] at h
  simpa using h

theorem seminorm_le_of_mem_spanIn (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hR : IsCenter P R) {T : Set K}
    (hT : T ⊆ P.R) {M : ℝ} (hM : 0 ≤ M) (hTM : ∀ x ∈ T, P.seminorm x ≤ M) : ∀ x ∈ spanIn R T, x ∈ P.R ∧ P.seminorm x ≤ M := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hTM x hx⟩
  | zero => exact ⟨P.R.zero_mem, by rw [seminorm_zero hCy]; exact hM⟩
  | add x y _ _ hx hy =>
      exact ⟨P.R.add_mem hx.1 hy.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_add_le_max hCy P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
      have ha : (a : K) ∈ P.R := hR.1 a.2
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨P.R.mul_mem ha hx.1, ?_⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P ha hx.1]
      calc P.seminorm a * P.seminorm x ≤ 1 * M :=
            mul_le_mul (hR.2 _ a.2).1 hx.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P x) zero_le_one
        _ = M := one_mul M

theorem untiltNorm_le_sSup_untiltIdealNorm (hCy : UntiltFieldIsValued Vp) {jF : ℕ} (F : EquivariantBoundaryVariety Λ K jF) {V : PointSpace Λ K} {I₀ : IdealSheaf Λ K}
    (hsub : ∀ R ∈ V, I₀ R ⊆ R) {c : ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V} {P : UntiltPoint Vp Λ K t}
    {jj : c.S →+* WittVector p O} {τ : Fin c.n → O} {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)}
    (hL : IsChartLift c (AlgHom.id Λ K) P jj τ) (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C jj J)
    (hd : IsDistinguished Vp (jj (c.C.definingEquation p))) {a : c.A} {s : c.S} (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    (haI : (a : K) ∈ I₀ (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj))))
    {ε : Fin c.n → O} {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hb : IsOpenUnitBallPoint Vp ε ψ) :
    (untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) : ℝ) ≤
      sSup {x | ∃ Q', InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q' ∧ x = untiltIdealNorm V I₀ Q'} := by
  obtain ⟨Q, hD, hcQ, -, hv⟩ := exists_untiltPoint_inUnitBall_of_isOpenUnitBallPoint hCy hL hGG hd hb
  have hRV : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c jj)) ∈ V := c.sub ⟨_, inferInstance, rfl⟩
  have hle1 : Q.seminorm (a : K) ≤ untiltIdealNorm V I₀ Q := by
    unfold untiltIdealNorm
    refine le_csSup ⟨1, ?_⟩ ⟨_, hRV, hcQ, _, haI, rfl⟩
    rintro x ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (hsub R' hR' hf)).1
  have hle2 : untiltIdealNorm V I₀ Q ≤ sSup {x | ∃ Q', InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q' ∧ x = untiltIdealNorm V I₀ Q'} := by
    refine le_csSup ⟨1, ?_⟩ ⟨Q, hD, rfl⟩
    rintro x ⟨Q', -, rfl⟩
    exact untiltIdealNorm_le_one V I₀ hsub Q'
  rw [← hv a s hs]
  exact hle1.trans hle2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
universe u

theorem schwarzLemmaOnRadiusBall_of_radiusIdealNormLtOne {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {m : ℕ} (t : Fin m → Λ) (hM : ModelProperties Λ) (hT : RadiusIdealNormLtOne Λ t) {jF : ℕ} (F : EquivariantBoundaryVariety Λ K jF)
    (eqv : PointSpace Λ K → Prop) : SchwarzLemmaOnRadiusBall (Vp := Vp) t F eqv := by
  intro hAC V T I₀ r₀ hW hI₀ P hP Q hB
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨W, hWm, hVW⟩ := hW.1
  have hVar : IsNormalVariety W := (hM.var hWm).1
  have hsub : ∀ R ∈ V, I₀ R ⊆ R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.idealSheaf_subset_of_isCoherentIdeal V I₀ hI₀.1 hVW.2
  have hTlt : untiltIdealNorm V T P < 1 := hT K Vp F eqv V T r₀ hAC hW P hP
  have hT0 : 0 ≤ untiltIdealNorm V T P := untiltIdealNorm_nonneg V T P
  obtain ⟨c, jP, jQ, τP, τQ, hChartLiftP, hLQ, hNear, hdV⟩ := hB
  simp only [Bool.false_eq_true, if_false] at hdV
  have hdVr : (chartDistance Vp c.C jP jQ : ℝ) ≤ untiltIdealNorm V T P := by
    have h := NNReal.coe_le_coe.2 hdV
    rwa [Real.coe_toNNReal _ hT0] at h
  have hd1 : chartDistance Vp c.C jP jQ < 1 := by
    have h := hdVr.trans_lt hTlt
    exact_mod_cast h
  have hdP : IsDistinguished Vp (jP (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jP τP hChartLiftP.2.1
  have hdQ : IsDistinguished Vp (jQ (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jQ τQ hLQ.2.1
  obtain ⟨J, hGG⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S c.C jP).1
  obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries Vp c.C jP τP J hChartLiftP.2.1 hGG
  obtain ⟨ε, ψ, hb, hspan, hcong⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointSurjective Vp c.n c.S hAC c.C jP jQ τP τQ J hChartLiftP.2.1 hLQ.2.1 hGG hNear hd1
  have hψv : ∀ s, untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) = untiltNorm Vp (jQ (c.C.definingEquation p)) (jQ s) := fun s => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ).2.2.2.2.2.2.1 _ _ (hcong s)).symm
  obtain ⟨-, hrad⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius Vp c.n c.S c.C jP τP J ε ψ hChartLiftP.2.1 hGG hb
  have hradeq : ballRadius Vp ε = chartDistance Vp c.C jP jQ := by
    rw [← hrad]
    unfold chartDistance
    refine Finset.sup_congr rfl fun i _ => ?_
    have e1 : (ψ.toRingHom.comp J) (c.C.definingEquation p) = ψ (J (c.C.definingEquation p)) := rfl
    rw [e1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan]
    congr 1
    apply (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ).2.2.2.2.2.2.1
    have e2 : ((ψ.toRingHom.comp J) (c.C.coord i) - jP (c.C.coord i)) - (jQ (c.C.coord i) - jP (c.C.coord i)) =
        -(jQ (c.C.coord i) - ψ (J (c.C.coord i))) := by
      show (ψ (J (c.C.coord i)) - jP (c.C.coord i)) - (jQ (c.C.coord i) - jP (c.C.coord i)) = _; ring
    rw [e2]
    exact (Ideal.neg_mem_iff _).2 (hcong _)
  have hrad1 : ballRadius Vp ε < 1 := hradeq ▸ hd1
  have hradT : (ballRadius Vp ε : ℝ) ≤ untiltIdealNorm V T P := by rw [hradeq]; exact hdVr
  obtain ⟨G, -, hGA, -, hG⟩ := hI₀.1 c.A c.chart c.sub
  set R := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (residueOfChart Vp c jP)) with hRdef
  have hRA : R ∈ spec c.A := ⟨_, inferInstance, rfl⟩
  have hRV : R ∈ V := c.sub hRA
  have hcP := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hChartLiftP hdP
  have hSCQ := hasSameCenter_of_near hNear hdQ
  have hcQ : IsCenter Q R := by
    have h := isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hLQ hdQ
    rwa [← openUnitBallIdeal_eq_of_hasSameCenter hCy c hSCQ hdP hdQ] at h
  set Sset := {x | ∃ Q', InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) V P Q' ∧ x = untiltIdealNorm V I₀ Q'} with hSdef
  have hS0 : 0 ≤ sSup Sset := Real.sSup_nonneg (by rintro x ⟨Q', -, rfl⟩; exact untiltIdealNorm_nonneg V I₀ Q')
  have hM0 : 0 ≤ max (untiltIdealNorm V I₀ P) (untiltIdealNorm V T P * sSup Sset) := le_max_of_le_left (untiltIdealNorm_nonneg _ _ _)
  have hgen : ∀ g ∈ G, Q.seminorm g ≤ max (untiltIdealNorm V I₀ P) (untiltIdealNorm V T P * sSup Sset) := by
    intro g hg
    obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c ⟨g, hGA hg⟩
    have hsI : ((⟨g, hGA hg⟩ : c.A) : K) ∈ I₀ R := by rw [hG R hRA]; exact Submodule.subset_span hg
    have hQv : Q.seminorm g = untiltNorm Vp (jQ (c.C.definingEquation p)) (jQ s) := seminorm_eq_of_isChartLift hCy hLQ ⟨g, hGA hg⟩ s hs
    rw [hQv, ← hψv s]
    have hyp : ∀ (ε' : Fin c.n → O)
        (ψ' : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        IsOpenUnitBallPoint Vp ε' ψ' → ballRadius Vp ε' < 1 →
          untiltNorm Vp (ψ' (distinguishedPowerSeries (∏ i, τP i ^ c.C.α i) h)) (ψ' (J s)) ≤ ⟨sSup Sset, hS0⟩ := by
      intro ε' ψ' hb' _
      have h1 := untiltNorm_le_sSup_untiltIdealNorm hCy F hsub hChartLiftP hGG hdP hs hsI hb'
      rw [← hΦ]
      exact_mod_cast h1
    have hsch := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemma Vp c.n _ h (J s) 1 ⟨sSup Sset, hS0⟩ hChartLiftP.2.1.2.2 one_pos le_rfl hyp ε ψ
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) hb (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.isOpenUnitBallPoint_constantCoeffAlgHom Vp c.n) hrad1
    rw [← hΦ, mul_one, mul_one, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, hGG.1, hGG.1] at hsch
    have hPs : (untiltNorm Vp (jP (c.C.definingEquation p)) (jP s) : ℝ) ≤ untiltIdealNorm V I₀ P := by
      rw [← seminorm_eq_of_isChartLift hCy hChartLiftP ⟨g, hGA hg⟩ s hs]
      unfold untiltIdealNorm
      refine le_csSup ⟨1, ?_⟩ ⟨R, hRV, hcP, _, hsI, rfl⟩
      rintro x ⟨R', hR', hc', f, hf, rfl⟩
      exact (hc'.2 f (hsub R' hR' hf)).1
    have hsch' : (untiltNorm Vp (ψ (J (c.C.definingEquation p))) (ψ (J s)) : ℝ) ≤
        max (untiltNorm Vp (jP (c.C.definingEquation p)) (jP s) : ℝ) (sSup Sset * ballRadius Vp ε) := by
      exact_mod_cast hsch
    refine hsch'.trans (max_le_max hPs ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hradT hS0
  have hu : untiltIdealNorm V I₀ Q = sSup {x | ∃ R ∈ V, IsCenter Q R ∧ ∃ f ∈ I₀ R, x = Q.seminorm f} := rfl
  rw [hu]
  apply Real.sSup_le _ hM0
  rintro x ⟨R', hR', hc', f, hf, rfl⟩
  have hR'e : R' = R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.isCenter_unique hCy hVar Q (hVW.1 hR') (hVW.1 hRV) hc' hcQ
  rw [hR'e, hG _ hRA] at hf
  have hGQ : G ⊆ Q.R := fun g hg => hcQ.1 (le_localizationAt c.A _ (hGA hg))
  exact (seminorm_le_of_mem_spanIn hCy Q hcQ hGQ hM0 hgen f hf).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
