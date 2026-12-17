import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOfIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SncCenterOpenUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearnessOnChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm
universe u

variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ}
  {tb : Fin mt → Λ} {φ : Λ →+* Λ} {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {j : ℕ}

theorem memOwnClosedRadiusBall_of_existsChartLiftAtCenter (hB : FrobeniusLiftBase Λ p κ red sb tb φ) (F : EquivariantBoundaryVariety Λ K j) (hp : F.p = p) (hsc : BoundaryContainsParameters F tb)
    (hSL : ExistsChartLiftAtCenter Λ p κ red sb tb φ Vp F) (eqv : PointSpace Λ K → Prop) : MemOwnClosedRadiusBall (Vp := Vp) tb F eqv := by
  intro hAC V T r₀ hW Q hQ
  obtain ⟨W₀, -, hVW⟩ := hW.1
  obtain ⟨R, hR, hc⟩ := hQ.1.2.2.1
  obtain ⟨c, jj, τ, -, hl⟩ :=
    hSL hB (FaithfulSMul.algebraMap_injective Λ K) hp hsc hAC V W₀ hVW hW.2.1 Q hQ R hR hc
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.inBall_self ⟨c, jj, τ, hl⟩ _

omit [IsLocalRing Λ] [FaithfulSMul Λ K] in
theorem seminorm_prod_coordinate_pow_lt_one {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K tb} {jj : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hP : IsChartLift c (AlgHom.id Λ K) P jj τ) :
    P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) < 1 := by
  rw [EvaluationAtCenter.seminorm_eq_of_isChartLift (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hP _ _ (EvaluationAtCenter.toQuotient_prod_pow_eq_mk c).symm]
  exact_mod_cast lt_of_le_of_lt
    (EvaluationAtCenter.untiltNorm_monomial_le_monomialValue hP.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hP.2.1)) hP.2.1.2.2

theorem inUnitBall_of_chartDistance_lt_one (hB : FrobeniusLiftBase Λ p κ red sb tb φ) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φ) (hAC : MonicPolynomialsHaveRoots Vp)
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {P Q : UntiltPoint Vp Λ K tb} {jj jj' : c.S →+* WittVector p O}
    {τ τ' : Fin c.n → O} (hP : IsChartLift c (AlgHom.id Λ K) P jj τ) (hQ : IsChartLift c (AlgHom.id Λ K) Q jj' τ')
    (hN : IsNear Vp c.C jj jj') (hd : chartDistance Vp c.C jj jj' < 1) : InUnitBall π U P Q := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have d1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj τ hP.2.1
  have d2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jj' τ' hQ.2.1
  have hSameCenter := EvaluationAtCenter.hasSameCenter_of_near hN d2
  have hc := EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hP d1
  have hcQ := EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hQ d2
  rw [← EvaluationAtCenter.openUnitBallIdeal_eq_of_hasSameCenter hCy c hSameCenter d1 d2] at hcQ
  have hres := EvaluationAtCenter.untiltFieldNorm_eval_sub_lt_one_of_hasSameCenter hCy hP hQ hSameCenter d1
  have hnear := EvaluationAtCenter.nearAt_of_isNear hCy hP hQ hN d1 hc hcQ
  have hRA : localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy d1 c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj)) ∈ spec c.A :=
    ⟨_, inferInstance, rfl⟩
  generalize localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy d1 c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj)) = R
    at hc hcQ hres hnear hRA
  have hAR : ∀ a ∈ c.A, a ∈ R := by
    obtain ⟨q, -, rfl⟩ := hRA
    exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have h1 : (1 : K) ∉ π R := by
    rw [c.pi R hRA]
    intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have hgU : IsUnitIn R ((∏ i, c.xA i ^ c.C.α i : c.A) : K) := ⟨hAR _ (Subtype.property _),
      fun h0 => by rw [h0, mul_zero] at hr; exact zero_ne_one hr,
      by rw [← eq_inv_of_mul_eq_one_left hr]; exact r.2⟩
    exact (hc.2 _ hgU.1).2.1 (seminorm_prod_coordinate_pow_lt_one hP) hgU
  refine ⟨R, c.sub hRA, ⟨hc, hcQ, hres⟩, hnear, fun m hm _ _ => ?_⟩
  obtain ⟨a, u, -, hu, ha0, rfl⟩ := hCM hB K π U c R hRA h1 m hm
  have hx : ∀ i, HaveCommonNonzeroTilt P Q (((c.xA i : c.A) : K) ^ a i) := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · apply haveCommonNonzeroTilt_pow
      obtain ⟨b, hb, hb1, hb2⟩ :=
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.openBallIffSameLeadingTerms Vp c.n c.S c.C jj jj' τ τ' hP.2.1 hQ.2.1 hN).1 hd i hi
      exact ⟨b, hb, isCloseToTeichmuller_of_isChartLift hP _ _ (c.hx i).symm b hb1, isCloseToTeichmuller_of_isChartLift hQ _ _ (c.hx i).symm b hb2⟩
    · rw [ha0 i hi, pow_zero]
      exact haveCommonNonzeroTilt_one P Q
  have hprod : HaveCommonNonzeroTilt P Q (∏ i, ((c.xA i : c.A) : K) ^ a i) :=
    Finset.prod_induction _ (HaveCommonNonzeroTilt P Q) (fun _ _ => haveCommonNonzeroTilt_mul) (haveCommonNonzeroTilt_one P Q) (fun i _ => hx i)
  obtain ⟨b, hb, ⟨_, s1⟩, ⟨_, s2⟩⟩ := haveCommonNonzeroTilt_mul hprod (haveCommonNonzeroTilt_of_isUnitIn hAC hc hcQ hres hu)
  exact ⟨b, hb, by exact_mod_cast s1, by exact_mod_cast s2⟩

theorem closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red sb tb φ) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φ) (F : EquivariantBoundaryVariety Λ K j)
    (eqv : PointSpace Λ K → Prop) : ClosedRadiusBallSubsetUnitBall Vp tb F eqv := by
  intro hAC V T r₀ hW P hP Q hb
  obtain ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩ := hb
  have hd' : chartDistance Vp c.C jj jj' ≤ (untiltIdealNorm V T P).toNNReal := by simpa using hd
  have hT : (untiltIdealNorm V T P).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]
    exact untiltIdealNorm_lt_one_of_mem_boundaryPoints hW hP
  exact inUnitBall_of_chartDistance_lt_one hB hCM hAC c hjP hjQ hsc (lt_of_le_of_lt hd' hT)

theorem unitBallEqChartBallOne_of_existsChartLiftAtCenter (hB : FrobeniusLiftBase Λ p κ red sb tb φ) (hX : ChartPointExtendsAlongChartMap.{u}) (F : EquivariantBoundaryVariety Λ K j) (hp : F.p = p)
    (hsc : BoundaryContainsParameters F tb) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φ) (hSL : ExistsChartLiftAtCenter Λ p κ red sb tb φ Vp F) :
    UnitBallEqChartBallOne Vp tb F := by
  intro hAC W W₀ hWo hsnc P hP Q
  constructor
  · rintro ⟨R, hRW, ⟨hcP, hcQ, -⟩, hnear, hmono⟩
    have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
    obtain ⟨hN1P, -, -, -, -, hN6P, -⟩ := hCy P.ξ P.dist
    obtain ⟨hN1Q, -, -, -, -, hN6Q, -⟩ := hCy Q.ξ Q.dist
    obtain ⟨c, jj, τ, hcR, hl⟩ :=
      hSL hB (FaithfulSMul.algebraMap_injective Λ K) hp hsc hAC W W₀ hWo hsnc P hP R hRW hcP
    have hAR : ∀ a ∈ c.A, (a : K) ∈ R := by
      obtain ⟨q, -, e⟩ := hcR
      intro a ha
      rw [e]
      exact Algebra.subset_adjoin (Or.inl ha)
    have hpi := c.pi R hcR
    set xa : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hxa
    have hxaR : xa ∈ R := hAR _ (∏ i, c.xA i ^ c.C.α i : c.A).2
    have hxa0 : xa ≠ 0 := by
      obtain ⟨⟨C, -⟩, -⟩ := hsnc R hRW
      obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
      have hm : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R (frameBoundaryIdeal F R) :=
        hrad ▸ ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
      obtain ⟨-, n, hn⟩ := hm
      intro h0
      have : spanIn R (frameBoundaryIdeal F R) = {0} := by rw [hpi, h0]; simp [spanIn]
      exact pow_ne_zero n (Units.ne_zero _) (Set.mem_singleton_iff.1 (this.subset hn))
    have hltQ : Q.seminorm xa < 1 := (hcQ.2 xa hxaR).2.2 ((hcP.2 xa hxaR).2.1 (seminorm_prod_coordinate_pow_lt_one hl))
    have hmon : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ boundaryMonoid (frameBoundaryIdeal F) R := by
      intro i hi
      obtain ⟨r, hr, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_monomial_eq_coordinate_mul c hi
      refine ⟨hAR _ (c.xA i).2, fun h0 => hxa0 (by rw [hxa, e, h0, zero_mul]), ?_⟩
      intro y hy
      rw [hpi] at hy
      unfold spanIn at hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hy)
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨R.mul_mem a.2 hxaR, 1, ?_⟩
      unfold spanIn
      rw [SetLike.mem_coe, pow_one, hxa, e]
      have hmem := Submodule.smul_mem (Submodule.span R {((c.xA i : c.A) : K)})
        (⟨(a : K) * r, R.mul_mem a.2 (hAR r hr)⟩ : R) (Submodule.subset_span (Set.mem_singleton _))
      rw [Subalgebra.smul_def, smul_eq_mul] at hmem
      convert hmem using 1
      show (a : K) * (((c.xA i : c.A) : K) * r) = ((a : K) * r) * ((c.xA i : c.A) : K)
      ring
    have hAP : ∀ a ∈ c.A, (a : K) ∈ P.R ∧ P.seminorm a ≤ 1 :=
      fun a ha => ⟨hcP.1 (hAR a ha), (hcP.2 a (hAR a ha)).1⟩
    have hAQ : ∀ a ∈ c.A, (a : K) ∈ Q.R ∧ Q.seminorm a ≤ 1 :=
      fun a ha => ⟨hcQ.1 (hAR a ha), (hcQ.2 a (hAR a ha)).1⟩
    have hsim := fun i (hi : i ∈ c.C.xs) =>
      hmono _ (hmon i hi) (hAP _ (c.xA i).2).1 (hAQ _ (c.xA i).2).1
    obtain ⟨jj', τ', hl'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one hX hAC hCy c Q hAQ (fun i hi => by
      obtain ⟨b, -, -, hb⟩ := hsim i hi
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_pos_of_untiltFieldNorm_sub_teichmuller_lt hCy _ hb) hltQ
    have hsc : IsNear Vp c.C jj jj' :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.nearOnChartOfNearAtCenter p O Vp hAC hCy _ W c R hcR P Q jj jj' τ τ' hl hl' hcP hcQ hnear
    refine ⟨c, jj, jj', τ, τ', hl, hl', hsc, ?_⟩
    simp only [↓reduceIte]
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.openBallIffSameLeadingTerms Vp c.n c.S c.C jj jj' τ τ' hl.2.1 hl'.2.1 hsc).2 (fun i hi => ?_)
    obtain ⟨b, hb0, hbP, hbQ⟩ := hsim i hi
    obtain ⟨hPt, ePt⟩ := hl.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
    obtain ⟨hQt, eQt⟩ := hl'.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
    refine ⟨b, hb0, ?_, ?_⟩
    · have e' : P.η ⟨((c.xA i : c.A) : K), (hAP _ (c.xA i).2).1⟩ =
          algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (jj (c.C.coord i))) := ePt.symm
      rw [e', ← map_sub, ← map_sub, hN6P, hN1P] at hbP
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hl)]
      exact hbP
    · have e' : Q.η ⟨((c.xA i : c.A) : K), (hAQ _ (c.xA i).2).1⟩ =
          algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (jj' (c.C.coord i))) := eQt.symm
      rw [e', ← map_sub, ← map_sub, hN6Q, hN1Q] at hbQ
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hl')]
      exact hbQ
  · rintro ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩
    exact inUnitBall_of_chartDistance_lt_one hB hCM hAC c hjP hjQ hsc (by simpa using hd)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
