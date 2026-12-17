import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.RigidityOfDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → Λ}

noncomputable def evalToField {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'}
    {R : Subalgebra Λ K'} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) : MvPolynomial (Fin l) D.cB.A →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp D.cB.A.val.toRingHom) X'.v
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def evalToPowerSeriesQuotient {nB l : ℕ} {SB : Type u} [CommRing SB] {L : Type u} [CommRing L] (CB : StrictLogChart p nB SB)
    (ιA : L →+* SB ⧸ Ideal.span {CB.definingEquation p}) (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)) (π₀ : O)
    (h : MvPowerSeries (Fin (nB + l)) (WittVector p O)) (hFF : ιB (CB.definingEquation p) = distinguishedPowerSeries π₀ h) (g : Fin l → WittVector p O) :
    MvPolynomial (Fin l) L →+* MvPowerSeries (Fin (nB + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h} :=
  MvPolynomial.eval₂Hom
    ((Ideal.Quotient.lift (Ideal.span {CB.definingEquation p}) ((Ideal.Quotient.mk _).comp ιB) (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [RingHom.comp_apply, map_mul, map_mul, hFF,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero])).comp ιA)
    (fun a => Ideal.Quotient.mk _ (MvPowerSeries.C (g a) * (1 + MvPowerSeries.X (Fin.natAdd nB a))))

def ExistsBallRingMap (Vp : PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Prop :=
  ∀ (CB : StrictLogChart p nB SB) (jB : SB →+* WittVector p O) (τB : Fin nB → O) (ρ : O),
    IsLift Vp CB jB τB → IsDistinguished Vp (jB (CB.definingEquation p)) →
    ∃ (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)) (h : MvPowerSeries (Fin (nB + l)) (WittVector p O)),
      ιB (CB.definingEquation p) = distinguishedPowerSeries (∏ i, τB i ^ CB.α i) h ∧ (∀ s, MvPowerSeries.constantCoeff (ιB s) = jB s) ∧
      ∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB (CB.coord i)) +
        MvPowerSeries.C (jB (CB.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)

def BaseLiftReadAtBallPoint (Vp : PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (CB : StrictLogChart p nB SB) (N : ℕ) (jB₁ jB₂ : SB →+* WittVector p O) (τB₁ τB₂ : Fin nB → O)
    (g₁ g₂ : Fin l → WittVector p O) (ρ : O) (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)),
    1 ≤ N → IsLift Vp CB jB₁ τB₁ → IsLift Vp CB jB₂ τB₂ → IsDistinguished Vp (jB₁ (CB.definingEquation p)) → IsDistinguished Vp (jB₂ (CB.definingEquation p)) →
    Vp.v ρ = Vp.v (∏ i, τB₁ i ^ CB.α i) ^ N →
    (∀ s, MvPowerSeries.constantCoeff (ιB s) = jB₁ s) →
    (∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB₁ (CB.coord i)) +
        MvPowerSeries.C (jB₁ (CB.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)) →
    UntiltFieldIsValued Vp →
    IsSimilar Vp CB N jB₁ jB₂ g₁ g₂ (Vp.v (∏ i, τB₁ i ^ CB.α i)) →
    ∃ (ε : Fin (nB + l) → O) (ψ : MvPowerSeries (Fin (nB + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint Vp ε ψ ∧ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (∀ s, jB₂ s - ψ (ιB s) ∈ Ideal.span {jB₂ (CB.definingEquation p)}) ∧
      ∀ a, g₂ a - ψ (MvPowerSeries.C (g₁ a) * (1 + MvPowerSeries.X (Fin.natAdd nB a))) ∈ Ideal.span {jB₂ (CB.definingEquation p)}
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def BallPointIsOpenMove : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp →
  ∀ R (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (P₁ : UntiltPoint Vp Λ K' t) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O)
    (τB : Fin D.cB.n → O) (ρ : O) (ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)) (h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)),
    P₁ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P₁ j₁ τ₁ → IsLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB →
    Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) →
    Vp.v ρ = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N →
    ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h → (∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)) →
    (∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
        MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logFactor i)) * WittVector.teichmuller p ρ) *
          MvPowerSeries.X (Fin.castAdd l i)) →
    ∀ (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
      ∃ Q : UntiltPoint Vp Λ K' t, Q.ξ = ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P₁ Q true ∧
        (∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
          ∃ hs : algebraMap K K' (a : K) ∈ Q.R,
            Q.η ⟨_, hs⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ (ιB sB)))) ∧
        ∀ a, ∃ ha : X'.v a ∈ Q.R, Q.η ⟨_, ha⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _
          (ψ (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a)))))
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → Λ}

structure WindowData {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (Vp : PerfectCompleteValuation p O) (N : ℕ) (j₁ : D.c.S →+* WittVector p O) (τ₁ : Fin D.c.n → O) where
  τB : Fin D.cB.n → O
  ρ : O
  ιB : D.cB.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)
  h : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)
  s0 : MvPolynomial (Fin l) D.cB.A
  a0 : O
  r : ℕ
  gen : Fin r → D.c.A
  num : Fin r → MvPolynomial (Fin l) D.cB.A
  numx : Fin D.c.n → MvPolynomial (Fin l) D.cB.A
  isLift_baseChart : IsLift Vp D.cB.C (j₁.comp D.B.L.Φ) τB
  hπB : Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ₁ i ^ D.c.C.α i)
  hρ : Vp.v ρ = Vp.v (∏ i, τ₁ i ^ D.c.C.α i) ^ N
  map_equation_eq_distinguishedPowerSeries : ιB (D.cB.C.definingEquation p) = distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h
  hcc : ∀ s, MvPowerSeries.constantCoeff (ιB s) = j₁ (D.B.L.Φ s)
  ht : ∀ i, ιB (D.cB.C.coord i) = MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.coord i))) +
    MvPowerSeries.C (j₁ (D.B.L.Φ (D.cB.C.logFactor i)) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)
  hker : ∀ x, evalToField D x = 0 → evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB (∏ i, τB i ^ D.cB.C.α i) h map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) x = 0
  hA0 : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn Λ (Algebra.adjoin Λ (Set.range (evalToField D)))
  hA0f : ∀ x : K', ∃ a b : MvPolynomial (Fin l) D.cB.A, evalToField D b ≠ 0 ∧ x = evalToField D a / evalToField D b
  hs0 : evalToField D s0 ≠ 0
  ha0 : a0 ≠ 0
  hs0n : ∀ (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
    ∀ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O), Ideal.Quotient.mk _ g = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB (∏ i, τB i ^ D.cB.C.α i) h map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) s0 →
      untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) = Vp.v a0
  chart_eq_adjoin_generator : (D.c.A : Subalgebra Λ K') = Algebra.adjoin Λ (Set.range fun i => ((gen i : D.c.A) : K'))
  hnum : ∀ i, ((gen i : D.c.A) : K') * evalToField D s0 = evalToField D (num i)
  hbd : ∀ i (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
    ∀ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O), Ideal.Quotient.mk _ g = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB (∏ i, τB i ^ D.cB.C.α i) h map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) (num i) →
      untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) ≤ Vp.v a0
  hx : ∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') * evalToField D s0 = evalToField D (numx i) ∧
    ∀ (ε : Fin (D.cB.n + l) → O) (ψ : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), IsOpenUnitBallPoint Vp ε ψ →
      ∀ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O), Ideal.Quotient.mk _ g = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι ιB (∏ i, τB i ^ D.cB.C.α i) h map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) (numx i) →
        untiltNorm Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) (ψ g) = Vp.v (τ₁ i) * Vp.v a0
end

section
variable (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ)

def ExistsWindowMapOfWindowData : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (R : Subalgebra Λ K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (j₁ : D.c.S →+* WittVector p O)
  (τ₁ : Fin D.c.n → O) (W : WindowData D Vp N j₁ τ₁), IsLift Vp D.c.C j₁ τ₁ → IsDistinguished Vp (j₁ (D.c.C.definingEquation p)) →
  ∃ κw : D.c.S →+* MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h},
    κw (D.c.C.definingEquation p) = 0 ∧
    (∀ s, ∃ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O), Ideal.Quotient.mk _ g = κw s ∧ MvPowerSeries.constantCoeff g = j₁ s) ∧
    (∀ i, ∃ g : MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O),
      Ideal.Quotient.mk _ (MvPowerSeries.C (j₁ (D.c.C.coord i)) + MvPowerSeries.C (j₁ (D.c.C.logFactor i)) * g) =
        κw (D.c.C.coord i) ∧ MvPowerSeries.constantCoeff g = 0) ∧
    ∀ (y : D.c.A) (s : D.c.S), Ideal.Quotient.mk _ s = D.c.fch.ι y →
      ∀ (a : MvPolynomial (Fin l) D.cB.A) (d : ℕ), (y : K') * evalToField D W.s0 ^ d = evalToField D a →
        κw s * evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB (∏ i, W.τB i ^ D.cB.C.α i) W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) W.s0 ^ d = evalToPowerSeriesQuotient D.cB.C D.cB.fch.ι W.ιB (∏ i, W.τB i ^ D.cB.C.α i) W.h W.map_equation_eq_distinguishedPowerSeries (fun a => j₁ (D.B.v a)) a
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
