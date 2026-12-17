import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.GradedTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.BallPointSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

noncomputable def teichmullerCharacter (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {l : ℕ}
    (γ : Fin l → Oˣ) (u : Fin l → ℤ) : (WittVector p O)ˣ :=
  ∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (γ k)) ^ u k

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k}

def ExistsTwistedUntiltPoint (F₀ : InvertibleBoundaryVariety k K 0 p tt) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Q : UntiltPoint Vp k K' tt) (γ : Fin l → Oˣ), Q.R ∈ X'.F.X → (∀ i, Vp.v ((γ i : O) - 1) < 1) →
    ∃ Q₀ : UntiltPoint Vp k K' tt, Q₀.ξ = Q.ξ ∧ Q₀.R ∈ X'.F.X ∧ (Q₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ↔ Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V) ∧
      (Q₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X ↔ Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X) ∧
      ∀ (u : Fin l → ℤ) (f : K'), f ∈ X'.F.G.pc u → (f ∈ Q₀.R ↔ f ∈ Q.R) ∧ Q₀.seminorm f = Q.seminorm f ∧
        ∀ (h : f ∈ Q.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
          (Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) ↔
          Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
            (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x)))
end

def ExistsTwistedUntiltPointOfStandingHyp (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → ExistsTwistedUntiltPoint p F₀ X' V Vp

namespace TwistedMoveLift

variable {k : Type u} [CommRing k]
variable {K' : Type u} [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem teichmullerCharacter_zero {l : ℕ} (γ : Fin l → Oˣ) : teichmullerCharacter p γ 0 = 1 := by
  simp [teichmullerCharacter]

theorem definingEquation_mem_span_untiltGenerator (hC : UntiltFieldIsValued Vp) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {U : PointSpace k K} {ι : K →ₐ[k] K'}
    {c : ZariskiChart p π U} {Q : UntiltPoint Vp k K' tt} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι Q j τ) :
    j (c.C.definingEquation p) ∈ Ideal.span {Q.ξ} := by
  haveI : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  obtain ⟨h, e⟩ := hL.2.2 0 (c.C.definingEquation p)
    (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have e0 : (⟨_, h⟩ : Q.R) = 0 := Subtype.ext (by simp)
  rw [e0, map_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ (IsFractionRing.injective (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ))).1 e)

theorem isChartLift_of_twisted_isLift {π : IdealSheaf k K'} {U : PointSpace k K'} (c : ZariskiChart p π U) {l : ℕ} (G : TorusGrading k K' l) (hinv : G.IsHomogeneous c.A)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C l) (hσ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 G c.A (c.C.definingEquation p) c.fch.ι)
    (hC : UntiltFieldIsValued Vp) {Q Q₀ : UntiltPoint Vp k K' tt} (hξ : Q₀.ξ = Q.ξ)
    (γ : Fin l → Oˣ) (hR : ∀ u f, f ∈ G.pc u → (f ∈ Q₀.R ↔ f ∈ Q.R)) (hv : ∀ u f, f ∈ G.pc u → Q₀.seminorm f = Q.seminorm f)
    (hη : ∀ u f, f ∈ G.pc u → ∀ (h : f ∈ Q.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
      Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) →
      Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
        (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x)))
    {j jc : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') Q j τ)
    (hjc : ∀ u s, s ∈ 𝒢.𝒜 u → jc s = (teichmullerCharacter p γ u : WittVector p O) * j s) (hLc : IsLift Vp c.C jc τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K') Q₀ jc τ := by
  have key : ∀ x ∈ ⨆ u, G.pc u ⊓ Subalgebra.toSubmodule c.A, ∃ (ha : x ∈ c.A) (h : x ∈ Q₀.R), Q₀.seminorm x ≤ 1 ∧
      ∃ s : c.S, Ideal.Quotient.mk _ s = c.fch.ι ⟨x, ha⟩ ∧
        algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ) (Ideal.Quotient.mk _ (jc s)) = Q₀.η ⟨x, h⟩ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem u x hx =>
      obtain ⟨s, hs, es⟩ := hσ.1 u ⟨x, hx.2⟩ hx.1
      obtain ⟨hQ, eQ⟩ := hL.2.2 ⟨x, hx.2⟩ s es
      have hQ0 : x ∈ Q₀.R := (hR u x hx.1).2 hQ
      exact ⟨hx.2, hQ0, by rw [hv u x hx.1]; exact (hL.1 x hx.2).2, s, es,
        by rw [hjc u s hs]; exact (hη u x hx.1 hQ hQ0 _ eQ.symm).symm⟩
    | zero =>
      refine ⟨zero_mem _, zero_mem _, by rw [LiftSpecialization.seminorm_zero hC Q₀]; exact zero_le_one, 0, (map_zero c.fch.ι).symm, ?_⟩
      rw [map_zero, map_zero, map_zero]; exact (map_zero Q₀.η).symm
    | add x y _ _ hx hy =>
      obtain ⟨a1, h1, v1, s1, e1, f1⟩ := hx
      obtain ⟨a2, h2, v2, s2, e2, f2⟩ := hy
      refine ⟨add_mem a1 a2, add_mem h1 h2, (LiftSpecialization.seminorm_add_le_max hC Q₀ h1 h2).trans (max_le v1 v2), s1 + s2, ?_, ?_⟩
      · rw [map_add, e1, e2, ← map_add]; rfl
      · rw [map_add, map_add, map_add, f1, f2, ← map_add]; rfl
  have hFF : jc (c.C.definingEquation p) ∈ Ideal.span {Q₀.ξ} := by
    rw [hjc 0 _ 𝒢.equation_mem_zero, teichmullerCharacter_zero, Units.val_one, one_mul, hξ]; exact definingEquation_mem_span_untiltGenerator hC hL
  refine ⟨fun a ha => ?_, hLc, fun a s hs => ?_⟩
  · obtain ⟨-, h, hv1, -⟩ := key a (hinv ha)
    exact ⟨h, hv1⟩
  · obtain ⟨_, h, -, s', e', f'⟩ := key a (hinv a.2)
    refine ⟨h, Eq.trans (congrArg _ (Ideal.Quotient.eq.2 ?_)) f'⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hs.trans e'.symm))
    rw [← map_sub, ← hy, map_mul]
    exact Ideal.mul_mem_left _ _ hFF

theorem exists_twisted_isLift {n J : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C J)
    (c : Fin J → (WittVector p O)ˣ) {j : S →+* WittVector p O} {τ : Fin n → O} (hj : IsLift Vp C j τ) :
    ∃ jc : S →+* WittVector p O,
      (∀ u s, s ∈ 𝒢.𝒜 u → jc s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j s) ∧
      IsLift Vp C jc τ := by
  obtain ⟨jc, hm⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.exists_twist_of_isLift 𝒢 Vp hj c
  refine ⟨jc, hm, fun i hi => ?_, hj.2⟩
  obtain ⟨w, hw, hw'⟩ := hj.1 i hi
  exact ⟨((∏ k, c k ^ 𝒢.wt i k : (WittVector p O)ˣ) : WittVector p O) * w, (Units.isUnit _).mul hw,
    by rw [hm _ _ (𝒢.ht i), hw']; ring⟩

theorem teichmuller_mem_span_teichmuller_of_v_le {a b : O} (h : Vp.v a ≤ Vp.v b) {ξ : WittVector p O} :
    WittVector.teichmuller p a ∈ Ideal.span ({WittVector.teichmuller p b, ξ} : Set (WittVector p O)) := by
  obtain ⟨u, hu⟩ := Vp.dvd_of_le a b h
  rw [hu, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem chartDistance_eq_and_isNear_of_twist {n J : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C J)
    (c : Fin J → (WittVector p O)ˣ) {j j' jc jc' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj' : IsLift Vp C j' τ')
    (hjc : IsLift Vp C jc τ) (hjc' : IsLift Vp C jc' τ')
    (hm : ∀ u s, s ∈ 𝒢.𝒜 u → jc s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j s)
    (hm' : ∀ u s, s ∈ 𝒢.𝒜 u → jc' s = ((∏ k, c k ^ u k : (WittVector p O)ˣ) : WittVector p O) * j' s) :
    chartDistance Vp C jc jc' = chartDistance Vp C j j' ∧ (IsNear Vp C j j' → IsNear Vp C jc jc') := by
  classical
  have hFF' : jc' (C.definingEquation p) = j' (C.definingEquation p) := by rw [hm' 0 _ 𝒢.equation_mem_zero]; simp
  obtain ⟨-, hM, -, -, -, -, -, -, -, hunit, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp n S C j' τ' hj')
  constructor
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    rw [hFF']
    refine Finset.sup_congr rfl fun i _ => ?_
    have ht : jc' (C.coord i) - jc (C.coord i) =
        ((∏ k, c k ^ 𝒢.wt i k : (WittVector p O)ˣ) : WittVector p O) * (j' (C.coord i) - j (C.coord i)) := by
      rw [hm' _ _ (𝒢.ht i), hm _ _ (𝒢.ht i)]; ring
    have hν : untiltNorm Vp (j' (C.definingEquation p)) (jc (C.logFactor i)) = untiltNorm Vp (j' (C.definingEquation p)) (j (C.logFactor i)) := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
      split_ifs
      · rw [hm _ _ (𝒢.ht i), hM, hunit _ (Units.isUnit _), one_mul]
      · simp only [map_one]
    rw [ht, hM, hunit _ (Units.isUnit _), one_mul, hν]
  · intro hs
    obtain ⟨ϖ, hϖ, hmem⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_sub_mem_span_of_isNear hs
    obtain ⟨ϖ', h1, h2, h3, h4⟩ : ∃ ϖ' : O, Vp.v ϖ' < 1 ∧ Vp.v ϖ ≤ Vp.v ϖ' ∧ Vp.v (∏ i, τ i ^ C.α i) ≤ Vp.v ϖ' ∧
        Vp.v (∏ i, τ' i ^ C.α i) ≤ Vp.v ϖ' := by
      obtain ⟨x, hx, hmax⟩ := ({ϖ, ∏ i, τ i ^ C.α i, ∏ i, τ' i ^ C.α i} : Finset O).exists_max_image Vp.v (by simp)
      refine ⟨x, ?_, hmax _ (by simp), hmax _ (by simp), hmax _ (by simp)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hϖ, hjc.2.2, hj'.2.2]
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ' h1 fun s => ?_
    set I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ϖ', jc' (C.definingEquation p)} with hI
    have hF : jc' (C.definingEquation p) ∈ I := Ideal.subset_span (by simp)
    have hx : ∀ {g : S →+* WittVector p O} {σ : Fin n → O}, IsLift Vp C g σ →
        Vp.v (∏ i, σ i ^ C.α i) ≤ Vp.v ϖ' → g C.monomial ∈ I :=
      fun hg hle => by
        obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hg
        rw [StrictLogChart.monomial, hW]; exact Ideal.mul_mem_right _ _ (teichmuller_mem_span_teichmuller_of_v_le hle)
    have hp : ((p : ℕ) : WittVector p O) ∈ I := by
      have e : ((p : ℕ) : WittVector p O) = jc' (C.definingEquation p) + jc' C.monomial * jc' C.g := by
        rw [StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]; ring
      rw [e]; exact I.add_mem hF (I.mul_mem_right _ (hx hjc' h4))
    have hcc : ∀ {g : S →+* WittVector p O}, g C.monomial ∈ I → ∀ s ∈ C.completionIdeal ^ 1, g s ∈ I := fun {g} hg s hs => by
      rw [pow_one] at hs
      refine (Ideal.span_le.2 ?_ : C.completionIdeal ≤ I.comap g) hs
      rintro _ (rfl | rfl)
      · show g _ ∈ I
        rw [map_natCast]; exact hp
      · exact hg
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.GradedTwistRingHom.induction_homogeneous_of_mem_completionIdeal_pow 𝒢 1 (fun s => jc' s - jc s ∈ I)
      (fun s hs => I.sub_mem (hcc (hx hjc' h4) s hs) (hcc (hx hjc h3) s hs)) (fun u s hs => ?_) (fun a b ha hb => ?_) s
    · rw [hm' u s hs, hm u s hs, ← mul_sub]
      refine I.mul_mem_left _ ((Ideal.span_le.2 ?_) (hmem s))
      rintro _ (rfl | rfl)
      · exact teichmuller_mem_span_teichmuller_of_v_le h2
      · rw [← hFF']; exact hF
    · show jc' (a + b) - jc (a + b) ∈ I
      rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem ha hb

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
