import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnderlyingPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
section
variable {Vp : PerfectCompleteValuation p O}
theorem norm_prod_pow_eq_v {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    {j : S →+* WittVector p O} {τ : Fin n → O} (hj : IsLift Vp C j τ) :
    untiltNorm Vp ξ (j (∏ i, C.coord i ^ C.α i)) = Vp.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨W, hW, e⟩ := CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hj
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [e, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 W hW, mul_one]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}
theorem span_definingEquation_eq_span {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : IsChartLift c (AlgHom.id Λ K) P j τ) : Ideal.span {j (c.C.definingEquation p)} = Ideal.span {P.ξ} := by
  obtain ⟨h0, e0⟩ := hL.2.2 0 (c.C.definingEquation p)
    (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
  have h00 : (⟨_, h0⟩ : P.R) = 0 := Subtype.ext (by simp)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_algebraMap_eq_zero P _ (by rw [e0, h00, map_zero]))
  have hU : IsUnit u := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp P.ξ _ u P.dist (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1)
    (by rw [← hu, mul_comm])
  rw [← hu]; exact Ideal.span_singleton_mul_left_unit hU _
theorem exists_isChartLift_teichmuller_of_isChartLift (hAC : MonicPolynomialsHaveRoots Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) : ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O),
      IsChartLift c (AlgHom.id Λ K) P j' τ' ∧ ∀ i, j' (c.C.coord i) = WittVector.teichmuller p (τ' i) := by
  have hd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  choose σ hσ using fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed Vp hAC _ hd (j (c.C.coord i))
  obtain ⟨τ', -, hC, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt Vp c.n c.S hAC c.C j τ σ hL.2.1 hd hσ
  obtain ⟨j', hj', -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) c.n c.S c.C τ'
  refine ⟨j', fun i => τ' (c.C.coord i), ⟨hL.1, (teichmullerLiftIsChartLift Vp c.n c.S c.C τ' j' hC.1 hj').1, fun a s hs => ?_⟩, hj'.2⟩
  obtain ⟨ha, e⟩ := hL.2.2 a s hs
  refine ⟨ha, ?_⟩
  rw [← e]; congr 1
  exact (Ideal.Quotient.eq.2 (span_definingEquation_eq_span hL ▸ (h j' hj').2 s)).symm
end
section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
theorem sub_mem_span_prime_prod_of_reduction_eq {D : DoubleChart p Λ TD.Kh kb TD.Kb} (hD : D ∈ TD.T.ch) (a : TD.AA) (b : TD.AAb) (x : D.R) (xb : D.Rb)
    (s s' : D.S) (hk : TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) (hx : (x : TD.Kh) = a)
    (hxb : (xb : TD.Kb) = b) (hs : D.ι x = Ideal.Quotient.mk _ s) (hs' : D.ιb xb = Ideal.Quotient.mk _ s') :
    s - s' ∈ Ideal.span {(p : D.S), ∏ i, D.C.coord i ^ D.C.α i} :=
  D.same1 x xb s s' hs.symm hs'.symm ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts hD).2.2.2.2.1 a b x xb hk hx hxb)
theorem compatibleReduction_of_mem {D : DoubleChart p Λ TD.Kh kb TD.Kb} (hD : D ∈ TD.T.ch) : IsReductionCompatible Vp red D := fun a => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.tie_of_mem_charts hD).2.2.2.2.1 _ _ _ _ (h a) rfl rfl
theorem exists_mem_algebraMap_eq_of_isChartLift (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {P : UntiltPoint Vp Λ KV t} {j : L.tauData.c.S →+* WittVector p O}
    {τ : Fin L.tauData.c.n → O} (hL : IsChartLift L.tauData.c (AlgHom.id Λ KV) P j τ) (a : L.doubleChart.zc.A) (s : L.tauData.c.S)
    (hs : Ideal.Quotient.mk _ (L.eS s) = L.doubleChart.zc.fch.ι a) : ∃ h : (a : KV) ∈ P.R,
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s)) = P.η ⟨_, h⟩ := by
  let a₀ : L.tauData.c.A := ⟨a, L.hA.symm ▸ a.2⟩
  obtain ⟨s₀, hs₀⟩ := exists_quotient_mk_eq_toQuotient L.tauData.c a₀
  obtain ⟨h, e⟩ := hL.2.2 a₀ s₀ hs₀
  refine ⟨h, Eq.trans ?_ e⟩
  congr 1
  let j' : L.doubleChart.zc.S →+* WittVector p O := j.comp L.eS.symm.toRingHom
  have hj' : ∀ x, j' (L.eS x) = j x := fun x => congrArg j (L.eS.symm_apply_apply x)
  have hpr : ∏ i, τ (Fin.cast L.hn.symm i) ^ L.doubleChart.zc.C.α i = ∏ i, τ i ^ L.tauData.c.C.α i := by
    rw [← (finCongr L.hn).prod_comp]
    exact Finset.prod_congr rfl fun i _ => by rw [← L.hα]; rfl
  have hl : IsLift Vp L.doubleChart.zc.C j' fun i => τ (Fin.cast L.hn.symm i) := by
    refine ⟨fun i hi => ?_, by rw [hpr]; exact hL.2.1.2⟩
    obtain ⟨w, hw, e⟩ := hL.2.1.1 (Fin.cast L.hn.symm i) ((L.hxs _).2 hi)
    have e2 : L.eS (L.tauData.c.C.coord (Fin.cast L.hn.symm i)) = L.doubleChart.zc.C.coord i := L.ht _
    exact ⟨w, hw, by rw [← e2, hj', e]⟩
  have h1 := L.hσ 0 0 (L.tauData.c.C.definingEquation p) rfl
    (by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _)
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : j (L.tauData.c.C.definingEquation p) = j' (L.doubleChart.zc.C.definingEquation p) * j' c := by rw [← hj', ← hc, map_mul, mul_comm]
  have hU := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ j' _ hl)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ j τ hL.2.1) h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hs.trans (L.hσ a₀ a s₀ rfl hs₀.symm)))
  rw [Ideal.Quotient.eq, ← span_definingEquation_eq_span hL, h2, Ideal.span_singleton_mul_right_unit hU, ← hj', ← hj' s₀, ← map_sub, ← hd,
    map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
theorem quotient_mk_prod_pow_eq_toQuotient {π : IdealSheaf Λ KV} {U : PointSpace Λ KV} (c : ZariskiChart p π U) :
    Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ c.C.α i) = c.fch.ι (∏ i, c.xA i ^ c.C.α i) := by
  simp only [map_prod, map_pow, c.hx]
theorem exists_isChartLift_teichmuller_of_mem_spec (hAC : MonicPolynomialsHaveRoots Vp) (hS : StandingHypotheses p F₀ X' V Vp N) (c : ZariskiChart p (pullback X'.F.X X'.F.π) V)
    {P : UntiltPoint Vp Λ KV t} (hP : P ∈ untiltTube X'.F V) {R : Subalgebra Λ KV} (hRV : R ∈ V) (hc : IsCenter P R)
    (hR : R ∈ spec c.A) : ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
      IsChartLift c (AlgHom.id Λ KV) P j τ ∧ ∀ i, j (c.C.coord i) = WittVector.teichmuller p (τ i) := by
  obtain ⟨R', hR', hc', -, h⟩ := LiftSpecialization.exists_isCenter_isChartLift_of_mem_untiltTube hAC X'.F V hS.2.2.2 P hP
  obtain ⟨W, hW, hVW⟩ := hS.2.2.2
  have e : R' = R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) (fun R hR R' hR' =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated Λ KV l X'.F W hW R (hVW.1 hR) R' (hVW.1 hR')) P hR' hRV hc' hc
  obtain ⟨j, τ, hj, -⟩ := h c (e ▸ hR)
  exact exists_isChartLift_teichmuller_of_isChartLift hAC hj
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer
