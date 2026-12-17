import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.UntiltNormOfUnitModMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OpenMoveComparisonOfRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSymmetry
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

namespace WittVectorResidueNorm

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem untiltNorm_prod_pow_mul_eq_of_wittVectorResidue_ne_zero {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {S : Type*} [CommRing S] {n : ℕ} (t : Fin n → S)
    (jP : S →+* WittVector p O) (τ : Fin n → O) (ht : ∀ i, jP (t i) = WittVector.teichmuller p (τ i))
    (a : Fin n → ℕ) (v : S) (hv : WittVectorResidue.wittVectorResidue Vp (jP v) ≠ 0) :
    untiltNorm Vp ξ (jP ((∏ i, t i ^ a i) * v)) = Vp.v (∏ i, τ i ^ a i) := by
  obtain ⟨hT, hM, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have e : jP (∏ i, t i ^ a i) = WittVector.teichmuller p (∏ i, τ i ^ a i) := by
    simp only [map_prod, map_pow, ht]
  rw [map_mul, hM, e, hT, (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp hξ _).2 hv, mul_one]

theorem wittVectorResidue_ne_zero_of_isUnit {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {x : WittVector p O} (hx : IsUnit x) : WittVectorResidue.wittVectorResidue Vp x ≠ 0 :=
  (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp hξ _).1 ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 x hx)

theorem wittVectorResidue_eq_of_mk_eq {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jP : S →+* WittVector p O}
    {τ : Fin n → O} (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) {x y : S}
    (h : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) x = Ideal.Quotient.mk _ y) :
    WittVectorResidue.wittVectorResidue Vp (jP x) = WittVectorResidue.wittVectorResidue Vp (jP y) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have hxy : x = y + c * C.definingEquation p := by rw [hc]; ring
  rw [hxy, map_add, map_add, map_mul, map_mul, WittVectorResidue.wittVectorResidue_definingEquation Vp hjP, mul_zero, add_zero]

theorem v_eq_one_of_v_sub_one_lt_one {c : O} (hc : Vp.v (c - 1) < 1) : Vp.v c = 1 := by
  have h1 : Vp.v (c - 1) < Vp.v 1 := by rw [Vp.v.map_one]; exact hc
  have h2 : Vp.v (1 + (c - 1)) = Vp.v 1 := Vp.v.map_add_eq_of_lt_left h1
  rw [add_sub_cancel, Vp.v.map_one] at h2
  exact h2

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

theorem isChartLift_baseChart {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : GradedChartAtPoint p F₀ X' V R) {P : UntiltPoint Vp Λ K' t} {j : D.c.S →+* WittVector p O} {τ : Fin D.c.n → O}
    (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') P (j.comp D.B.L.Φ) (fun i => ∏ l, τ l ^ D.B.L.a i l) := by
  refine ⟨fun a ha => ?_, MoveBallIsometry.isLift_comp_logLift Vp D.B.L hP.2.1, fun a sB hs => ?_⟩
  · obtain ⟨sB, hsB⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
    obtain ⟨a', e, -⟩ := D.hΦ ⟨a, ha⟩ sB hsB
    have e' : (IsScalarTower.toAlgHom Λ K K') a = (a' : K') := e.symm
    rw [e']; exact hP.1 _ a'.2
  · obtain ⟨a', e, hι⟩ := D.hΦ a sB hs
    obtain ⟨h, hη⟩ := hP.2.2 a' _ hι.symm
    have e' : (IsScalarTower.toAlgHom Λ K K') (a : K) = (a' : K') := e.symm
    refine ⟨by rw [e']; exact h, ?_⟩
    rw [RingHom.comp_apply, hη]
    congr 1
    exact Subtype.ext e'.symm

theorem seminorm_var_eq_of_isMove {F₀ : EquivariantBoundaryVariety Λ K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {P Q : UntiltPoint Vp Λ K' t} (hCy : UntiltFieldIsValued Vp)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true) (a : Fin l) : Q.seminorm (X'.v a) = P.seminorm (X'.v a) := by
  obtain ⟨vb, c, hP, hQ, hc⟩ := hM.2.2.2 a
  have hc1 : Vp.v c = 1 := v_eq_one_of_v_sub_one_lt_one (by simpa using hc)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_eq_uNorm_teichmuller_of_isTiltAt hCy P hP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_eq_uNorm_teichmuller_of_isTiltAt hCy Q hQ,
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ Q.dist).1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ P.dist).1, map_mul, hc1, mul_one]

end

end WittVectorResidueNorm

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WittVectorResidueNorm in
theorem hasOpenMoveValuationComparison_of_readingHypotheses (hP : ReadingHypotheses Λ p κ red s t φ) (hC : OpenMovePreservesTubeAndCenter Λ p κ red s t φ)
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSymm Λ) : HasOpenMoveValuationComparison Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V hT O _ _ _ Vp hAC hCy hStd R D P Q hR hPt hcP hM
  obtain ⟨hTL, hMB, hEU, hPR, hMU⟩ := hP hB K K' F₀ N X' V hT O Vp hAC hCy hStd
  obtain ⟨hQt, -⟩ := hC hB K K' F₀ N X' V hT O Vp hAC hCy hStd P Q hPt hM
  have hQP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q P true :=
    hS K K' p O Vp κ red e m s t φ hB hAC hCy F₀ (some N) (j + 1) X' hT.1 P Q hM
  have hcQ : IsCenter Q R := (hC hB K K' F₀ N X' V hT O Vp hAC hCy hStd Q P hQt hQP).2 R hR hcP
  obtain ⟨jP, τ, hjP, hteich⟩ := hTL R D.c P hR hPt hcP D.mem
  have hjB := isChartLift_baseChart D.toGradedChartAtPoint hjP
  obtain ⟨β, jβ, τβ, hβ, hmβ, hQβ⟩ := hMB D.cB P Q _ _ hPt hjB hM
  have hdist : IsDistinguished Vp (jP (D.c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp _ _ D.c.C jP τ hjP.2.1
  obtain ⟨J, hJ1, hJb, hJd, hJψ⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.hasPointLifts Vp D.c.C D.cB.C D.B N D.S₁ D.G hAC hT.2 jP τ β hjP.2.1 hdist (fun b => (hβ b).le)
  have hlψ := MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift Vp D.cB.C N hT.2 _ _ _ β hjB.2.1 hJψ
  have hJψ' : J.comp D.G.ψ = jβ := hMU D.cB.C N _ _ _ β
    ⟨NearTeichmullerApproximation.exists_sub_mem_span_p_teichmuller_of_isNear Vp D.cB.C _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp _ _ D.cB.C _ _ hlψ) hJψ.1, hJψ.2⟩ hmβ
  have hJι : ∀ x, J (D.G.ι₁ x) = jP x := fun x => RingHom.congr_fun hJ1 x
  obtain ⟨hN1, hNmul, hNadd, -, hN0, hNle, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hJd
  have hone : WittVectorResidue.wittVectorResidue Vp (jP 1) ≠ 0 := wittVectorResidue_ne_zero_of_isUnit hdist (isUnit_one.map jP)
  have hEg : untiltNorm Vp (J D.G.FFn) (J D.G.g) = 1 := by
    obtain ⟨u, hu⟩ := D.G.loc.unit.map D.G.e
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.c.C.definingEquation p}) u.1
    obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.c.C.definingEquation p}) u⁻¹.1
    have hres := WittVectorResidue.wittVectorResidue_eq_of_sub_mem_span Vp D.G hjP.2.1 J hJ1 β hJb hβ D.G.g x
      (by rw [hx, ← hu, sub_self]; exact Ideal.zero_mem _)
    have h1 : WittVectorResidue.wittVectorResidue Vp (jP (x * x')) = WittVectorResidue.wittVectorResidue Vp (jP 1) :=
      wittVectorResidue_eq_of_mk_eq hjP.2.1 (by rw [map_mul, hx, hx', Units.mul_inv, map_one])
    have hne : WittVectorResidue.wittVectorResidue Vp (jP x) ≠ 0 := fun h0 => hone (by rw [← h1, map_mul, map_mul, h0, zero_mul])
    exact (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp hJd _).2 (hres ▸ hne)
  have hva : ∀ a, (untiltNorm Vp (J D.G.FFn) (J (D.G.ι₁ (D.B.v a))) : ℝ) = Q.seminorm (X'.v a) := by
    intro a
    obtain ⟨a', e1, e2⟩ := D.hv a
    have hu := wittVectorResidue_ne_zero_of_isUnit hdist ((D.B.uv_unit a).map jP)
    rw [seminorm_var_eq_of_isMove hCy hM a, ← e1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_eq_untiltNorm_of_isChartLift hjP a' _ e2.symm, hJι, D.B.hv a,
      untiltNorm_prod_pow_mul_eq_of_wittVectorResidue_ne_zero hJd _ jP τ hteich _ _ hu, untiltNorm_prod_pow_mul_eq_of_wittVectorResidue_ne_zero hdist _ jP τ hteich _ _ hu]
  have h01 : ∀ x, 0 ≤ (untiltNorm Vp (J D.G.FFn) (J x) : ℝ) ∧ (untiltNorm Vp (J D.G.FFn) (J x) : ℝ) ≤ 1 :=
    fun x => ⟨NNReal.coe_nonneg _, by exact_mod_cast hNle _⟩
  have hmul : ∀ x y, (untiltNorm Vp (J D.G.FFn) (J (x * y)) : ℝ) =
      (untiltNorm Vp (J D.G.FFn) (J x) : ℝ) * (untiltNorm Vp (J D.G.FFn) (J y) : ℝ) :=
    fun x y => by simp only [map_mul, hNmul, NNReal.coe_mul]
  have hadd : ∀ x y, (untiltNorm Vp (J D.G.FFn) (J (x + y)) : ℝ) ≤
      max (untiltNorm Vp (J D.G.FFn) (J x) : ℝ) (untiltNorm Vp (J D.G.FFn) (J y) : ℝ) := fun x y => by
    rw [map_add]; exact_mod_cast hNadd _ _
  refine ⟨fun x => (untiltNorm Vp (J D.G.FFn) (J x) : ℝ), h01, hmul, hadd, fun f hf => ?_, fun a v hv => ?_,
    fun w x a z k M hsw ha hx hM => hPR R D Q J jβ τβ hR hQt hcQ hJd hJψ' hQβ hva hEg w x a z k M hsw ha hx hM⟩
  · simp only [hEU R D P jP τ J β hcP hjP hJ1 hJb hβ hJd f hf, NNReal.coe_one]
  · obtain ⟨v', hU, y, hy⟩ := hv
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.c.C.definingEquation p}) (D.c.fch.ι v')
    have hPv : P.seminorm ((v' : D.c.A) : K') = 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_one_of_isUnitIn hcP hU
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_eq_untiltNorm_of_isChartLift hjP v' s' hs'] at hPv
    have hne : WittVectorResidue.wittVectorResidue Vp (jP s') ≠ 0 := (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp hdist _).1 (by exact_mod_cast hPv)
    have hc : WittVectorResidue.wittVectorResidue Vp (jP v) = WittVectorResidue.wittVectorResidue Vp (jP (s' + D.c.C.monomial * y)) :=
      wittVectorResidue_eq_of_mk_eq hjP.2.1 (by rw [map_add, hs', ← hy]; ring)
    rw [map_add, map_add, map_mul, map_mul, WittVectorResidue.wittVectorResidue_monomial Vp hjP.2.1, zero_mul, add_zero] at hc
    have hmk : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) ((∏ i, D.c.C.coord i ^ a i) * 1) =
        D.c.fch.ι (∏ i, D.c.xA i ^ a i) := by
      simp only [mul_one, map_prod, map_pow, D.c.hx]
    show (untiltNorm Vp (J D.G.FFn) (J (D.G.ι₁ _)) : ℝ) = _
    rw [hJι, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_eq_untiltNorm_of_isChartLift hjP _ _ hmk, untiltNorm_prod_pow_mul_eq_of_wittVectorResidue_ne_zero hJd _ jP τ hteich a v (hc ▸ hne),
      untiltNorm_prod_pow_mul_eq_of_wittVectorResidue_ne_zero hdist _ jP τ hteich a 1 hone]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
