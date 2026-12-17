import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltTubeBoundaryMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u
namespace EvalToField
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}
variable {F₀ : InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem eval_congr (Q : UntiltPoint Vp k K' t) {x y : K'} (hx : x ∈ Q.R) (hy : y ∈ Q.R) (e : x = y) :
    Q.η ⟨x, hx⟩ = Q.η ⟨y, hy⟩ := by subst e; rfl

noncomputable def quotientToUntiltRing {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (Φ : MvPowerSeries (Fin n) (WittVector p O)) (ξ : WittVector p O) (hξ : ξ = ψ Φ) :
    MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ} →+* UntiltRing Vp ξ :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {ξ})).comp ψ.toRingHom) (fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [map_mul, hξ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem exists_eval_evalToField_eq_quotientToUntiltRing (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (Q : UntiltPoint Vp k K' t)
    (ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (π₀ : O)
    (h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (hFF : ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries π₀ h) (g : Fin l → WittVector p O)
    (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hξ : Q.ξ = ψ (distinguishedPowerSeries π₀ h))
    (hB : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → ∃ hs : algebraMap K K' (a : K) ∈ Q.R,
      Q.η ⟨_, hs⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ (ιB sB))))
    (hv : ∀ a, ∃ ha : X'.v a ∈ Q.R, Q.η ⟨_, ha⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _
      (ψ (MvPowerSeries.C (g a) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))))
    (x : MvPolynomial (Fin l) D.cB.A) :
    ∃ hx : evalToField D x ∈ Q.R, Q.η ⟨_, hx⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
      (quotientToUntiltRing (Vp := Vp) ψ _ Q.ξ hξ (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g x)) := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨s, hsa⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
    obtain ⟨hs, e⟩ := hB a s hsa
    have hx : evalToField D (MvPolynomial.C a) ∈ Q.R := by rw [evalToField_C]; exact hs
    refine ⟨hx, ?_⟩
    rw [eval_congr Q hx hs (evalToField_C D a), e, evalToPowerSeriesQuotient, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← hsa]
    rfl
  | add a b ha hb =>
    obtain ⟨ha', ea⟩ := ha
    obtain ⟨hb', eb⟩ := hb
    have hx : evalToField D (a + b) ∈ Q.R := by rw [map_add]; exact Q.R.add_mem ha' hb'
    refine ⟨hx, ?_⟩
    have e1 : (⟨evalToField D (a + b), hx⟩ : Q.R) = ⟨evalToField D a, ha'⟩ + ⟨evalToField D b, hb'⟩ := Subtype.ext (map_add _ _ _)
    rw [e1, map_add, ea, eb, map_add (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g), map_add, map_add]
  | mul_X a n ha =>
    obtain ⟨ha', ea⟩ := ha
    obtain ⟨hn, en⟩ := hv n
    have hx : evalToField D (a * MvPolynomial.X n) ∈ Q.R := by rw [map_mul, evalToField_X]; exact Q.R.mul_mem ha' hn
    refine ⟨hx, ?_⟩
    have e1 : (⟨evalToField D (a * MvPolynomial.X n), hx⟩ : Q.R) = ⟨evalToField D a, ha'⟩ * ⟨X'.v n, hn⟩ :=
      Subtype.ext (by show evalToField D (a * MvPolynomial.X n) = evalToField D a * X'.v n; rw [map_mul, evalToField_X])
    have e2 : evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g (MvPolynomial.X n) = Ideal.Quotient.mk _
        (MvPowerSeries.C (g n) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n n))) := MvPolynomial.eval₂Hom_X' _ _ _
    rw [e1, map_mul, ea, en, map_mul (evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g), e2,
      map_mul (quotientToUntiltRing (Vp := Vp) ψ _ Q.ξ hξ), map_mul (algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ))]
    rfl

theorem evalToField_mem_support_and_seminorm_eq_untiltNorm (hC : UntiltFieldIsValued Vp) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (Q : UntiltPoint Vp k K' t)
    (ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (π₀ : O)
    (h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (hFF : ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries π₀ h) (g : Fin l → WittVector p O)
    (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hξ : Q.ξ = ψ (distinguishedPowerSeries π₀ h))
    (hB : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a → ∃ hs : algebraMap K K' (a : K) ∈ Q.R,
      Q.η ⟨_, hs⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ (ιB sB))))
    (hv : ∀ a, ∃ ha : X'.v a ∈ Q.R, Q.η ⟨_, ha⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _
      (ψ (MvPowerSeries.C (g a) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))))
    (x : MvPolynomial (Fin l) D.cB.A) :
    evalToField D x ∈ Q.R ∧ ∀ G, Ideal.Quotient.mk _ G = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB π₀ h hFF g x →
      Q.seminorm (evalToField D x) = (untiltNorm Vp Q.ξ (ψ G) : ℝ) := by
  obtain ⟨hx, e⟩ := exists_eval_evalToField_eq_quotientToUntiltRing D Q ιB π₀ h hFF g ψ hξ hB hv x
  refine ⟨hx, fun G hG => ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_eq_untiltFieldNorm Q hx, e, ← hG]
  exact congrArg _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.untiltFieldNorm_algebraMap_mk hC Q.dist (ψ G))
end EvalToField
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
