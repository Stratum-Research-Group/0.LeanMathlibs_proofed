import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.ChartLiftCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitBallSubalgebraSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictionOfUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CanonicalLiftUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitsInClosedUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOfIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorusVarietyOfTiltCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ComapTiltPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {mt : ℕ} {t : Fin mt → Λ}

theorem exists_mem_boundaryPoints_untiltIdealNorm_eq [FaithfulSMul Λ K] (hC : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V : PointSpace Λ K} (hVar : IsNormalVariety V)
    {J0 : IdealSheaf Λ K} (hJ0 : F.IsAdmissibleIdeal F.X J0) (hVW : V ⊆ normalizedBlowup F.X J0)
    (c : ZariskiChart p (pullback F.X F.π) V) (Q : UntiltPoint Vp Λ K t) (jz : c.S →+* WittVector p O)
    (τ : Fin c.n → O) (hQ : IsChartLift c (AlgHom.id Λ K) Q jz τ) :
    ∃ Q₀ ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsChartLift c (AlgHom.id Λ K) Q₀ jz τ ∧
      ∀ J : IdealSheaf Λ K, IsCoherentIdeal V J → untiltIdealNorm V J Q₀ = untiltIdealNorm V J Q := by
  have hA : ∀ a ∈ c.A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha => hQ.1 a ha
  have h : c.A ≤ Q.R := fun a ha => (hA a ha).1
  have hRRs : localizedSupport Q h ∈ spec c.A := ⟨vanishingPrime Q h, vanishingPrime_isPrime Q h, rfl⟩
  have hRRV : localizedSupport Q h ∈ V := c.sub hRRs
  set s0 : c.S := ∏ i, c.C.coord i ^ c.C.α i with hs0
  set m : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hm
  have hmA : m ∈ c.A := (∏ i, c.xA i ^ c.C.α i : c.A).2
  obtain ⟨hmQ, he⟩ := hQ.2.2 (∏ i, c.xA i ^ c.C.α i) s0 (by simp only [hs0, map_prod, map_pow, c.hx])
  have hmQ' : m ∈ Q.R := hmQ
  obtain ⟨h1, -, -, -, hz, halg, -⟩ := hC Q.ξ Q.dist
  have heta : Q.η ⟨m, hmQ'⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (jz s0)) := he.symm
  have hQm : Q.seminorm m = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    unfold UntiltPoint.seminorm; rw [dif_pos hmQ', heta, halg, h1, GradedChartHypotheses.TwistedMoveLift.untiltNorm_map_prod_coord_pow Q.dist c.C hQ.2.1]
  have hpos : (0 : ℝ) < Vp.v (∏ i, τ i ^ c.C.α i) := by
    have h0 := hQ.2.1.2.1
    exact_mod_cast (pos_iff_ne_zero.2 fun e => h0 (Vp.eq_zero _ e))
  have hlt1 : (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) < 1 := by exact_mod_cast hQ.2.1.2.2
  have hne : Q.η ⟨m, hmQ'⟩ ≠ 0 := by
    intro e
    have : Q.seminorm m = 0 := by unfold UntiltPoint.seminorm; rw [dif_pos hmQ', e, (hz 0).2 rfl]; rfl
    linarith
  have hnq : (⟨m, hmA⟩ : c.A) ∉ vanishingPrime Q h := (notMem_vanishingPrime_iff_isUnitIn Q h _).2 ((eval_ne_zero_iff_isUnitIn Q ⟨m, hmQ'⟩).1 hne)
  have hmU : IsUnitIn (localizedSupport Q h) m := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_localization_iff (vanishingPrime_isPrime Q h) ⟨m, hmA⟩).2 hnq
  have h1pull : (1 : K) ∈ pullback F.X F.π (localizedSupport Q h) := by
    rw [c.pi _ hRRs]; exact ChartLiftSupremum.CoherentIdealMembership.one_mem_spanIn_of_isUnit (Submodule.subset_span rfl) hmU
  have : IsLocalRing (localizedSupport Q h) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization.isLocalRing_localizationAt (vanishingPrime_isPrime Q h)
  obtain ⟨hRRX, h1π⟩ := GradedChartHypotheses.LiftSpecialization.mem_space_of_mem_normalizedBlowup F hJ0 (hVW hRRV) h1pull
  obtain ⟨Rc, hRc, hcc⟩ := CanonicalLift.exists_isCenter_of_le_one (shadow Q h) c.A (fun a =>
    ⟨le_localizedSupport Q h a.2, by rw [shadow_seminorm Q h (le_localizedSupport Q h a.2)]; exact (hA a a.2).2⟩)
  have hRcV : Rc ∈ V := c.sub hRc
  have hmR : m ∈ (shadow Q h).R := le_localizedSupport Q h hmA
  have hlt : untiltIdealNorm F.X F.π (shadow Q h) < 1 := by
    refine lt_of_le_of_lt ?_ (show (shadow Q h).seminorm m < 1 by rw [shadow_seminorm Q h hmR, hQm]; exact hlt1)
    apply Real.sSup_le _ (GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC _ _)
    rintro t ⟨R0, hR0, c0, f, hf, rfl⟩
    obtain ⟨R1, hR1, hd1⟩ := GradedChartHypotheses.LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW hRcV)
    have c1 : IsCenter (shadow Q h) R1 := isCenter_of_dominates hcc hd1
    have e : R0 = R1 := GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC F.var _ hR0 hR1 c0 c1
    subst e
    have hfp : f ∈ pullback F.X F.π Rc := Submodule.subset_span ⟨R0, hR0, hd1, hf⟩
    rw [c.pi _ hRc] at hfp
    change f ∈ Submodule.span Rc {m} at hfp
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hfp
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hrR : (r : K) ∈ (shadow Q h).R := hcc.1 r.2
    rw [GradedChartHypotheses.LiftSpecialization.seminorm_mul hC _ hrR hmR]
    exact mul_le_of_le_one_left (GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC _ _) (hcc.2 _ r.2).1
  refine ⟨shadow Q h, ⟨⟨hRRX, h1π, ⟨Rc, hRcV, hcc⟩, hlt⟩, hlt⟩,
    ⟨fun a ha => ⟨le_localizedSupport Q h ha, ?_⟩, hQ.2.1, fun a s hs => ?_⟩, fun J hJ => ?_⟩
  · show (shadow Q h).seminorm a ≤ 1
    rw [shadow_seminorm Q h (le_localizedSupport Q h ha)]; exact (hA a ha).2
  · obtain ⟨_hs, hes⟩ := hQ.2.2 a s hs
    exact ⟨le_localizedSupport Q h a.2, hes⟩
  · have hJsub : ∀ R0 ∈ V, J R0 ⊆ R0 := fun R0 hR0 =>
      GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal hVar hJ hR0
    have cQ : IsCenter Q Rc := (isCenter_shadow_iff Q h hcc.1).1 hcc
    unfold untiltIdealNorm
    congr 1
    ext t
    constructor
    · rintro ⟨R0, hR0, c0, f, hf, rfl⟩
      exact ⟨R0, hR0, (isCenter_shadow_iff Q h c0.1).1 c0, f, hf, shadow_seminorm Q h (c0.1 (hJsub R0 hR0 hf))⟩
    · rintro ⟨R0, hR0, c0, f, hf, rfl⟩
      obtain rfl := GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC hVar Q hR0 hRcV c0 cQ
      exact ⟨R0, hR0, hcc, f, hf, (shadow_seminorm Q h (hcc.1 (hJsub R0 hR0 hf))).symm⟩

theorem seminorm_eq_of_spanIn_eq_of_isCenter (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) {a b : K}
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ∈ spanIn R {b}) (hba : b ∈ spanIn R {a}) : P.seminorm a = P.seminorm b := by
  apply le_antisymm
  · exact (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hc (by simpa using hb) (P.seminorm b) (GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P b)
      (fun s hs => by rw [Set.mem_singleton_iff.1 hs]) a hab).2
  · exact (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hc (by simpa using ha) (P.seminorm a) (GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P a)
      (fun s hs => by rw [Set.mem_singleton_iff.1 hs]) b hba).2

variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
theorem seminorm_eq_untiltNorm_of_isChartLift (hC : UntiltFieldIsValued Vp) {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t}
    {jP : D.S →+* WittVector p O} (hP : D.IsChartLift Vp P jP) (x : D.R) (s : D.S)
    (hs : Ideal.Quotient.mk _ s = D.ι x) : P.seminorm (x : K) = (untiltNorm Vp P.ξ (jP s) : ℝ) := by
  obtain ⟨hmem, -, -, -, hη⟩ := hP
  unfold UntiltPoint.seminorm
  rw [dif_pos (hmem x)]
  have e := hη x s hs
  rw [e, (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1]

theorem seminorm_le_one_of_isChartLift (hC : UntiltFieldIsValued Vp) {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t}
    {jP : D.S →+* WittVector p O} (hP : D.IsChartLift Vp P jP) (x : D.R) : P.seminorm (x : K) ≤ 1 := by
  obtain ⟨hmem, -, -, -, hη⟩ := hP
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  unfold UntiltPoint.seminorm
  rw [dif_pos (hmem x)]
  have e := hη x s hs
  rw [e]
  exact_mod_cast ((hC P.ξ P.dist).2.2.2.2.2.2 _).2 ⟨_, rfl⟩

theorem seminorm_pow (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ P.R) (n : ℕ) : P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => simp [GradedChartHypotheses.LiftSpecialization.seminorm_one hC P]
  | succ n ih => rw [pow_succ, GradedChartHypotheses.LiftSpecialization.seminorm_mul hC P (pow_mem hx n) hx, ih, pow_succ]

theorem seminorm_eq_one_of_isUnit_of_isChartLift (hC : UntiltFieldIsValued Vp) {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t}
    {jP : D.S →+* WittVector p O} (hP : D.IsChartLift Vp P jP) {u : D.R} (hu : IsUnit u) : P.seminorm (u : K) = 1 := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hmem := hP.1
  have h1 := seminorm_le_one_of_isChartLift hC hP u
  have h2 := seminorm_le_one_of_isChartLift hC hP w
  have e : P.seminorm (u : K) * P.seminorm (w : K) = 1 := by
    rw [← GradedChartHypotheses.LiftSpecialization.seminorm_mul hC P (hmem u) (hmem w), ← Subalgebra.coe_mul, hw, Subalgebra.coe_one,
      GradedChartHypotheses.LiftSpecialization.seminorm_one hC P]
  have h0 := GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P (u : K)
  have h0' := GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P (w : K)
  nlinarith

theorem spanIn_image_spanIn_subset {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] (ι : K →ₐ[Λ] K')
    {R₀ : Subalgebra Λ K} {R : Subalgebra Λ K'} (hsub : ∀ x ∈ R₀, ι x ∈ R) (b : K) :
    spanIn R (ι '' (spanIn R₀ {b} : Set K)) ⊆ spanIn R {ι b} := by
  change ((Submodule.span R (ι '' (spanIn R₀ {b} : Set K)) : Set K')) ⊆ (Submodule.span R {ι b} : Set K')
  apply SetLike.coe_subset_coe.2
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ Submodule.span R₀ ({b} : Set K) := hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  refine Submodule.mem_span_singleton.2 ⟨⟨ι a, hsub a a.2⟩, ?_⟩
  change ι (a : K) * ι b = ι ((a : K) * b)
  rw [map_mul]

end

variable {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ}
  {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om omD : UntiltPointRel Vp Λ KV t}
theorem untiltIdealNorm_liftIdeal_pow_eq_untiltNorm_prod (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    {Dc : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb} (hDc : Dc ∈ yy.tiltData.T.ch) {P : UntiltPoint Vp Λ yy.tiltData.Kh t}
    {jP : Dc.S →+* WittVector p O} (hP : Dc.IsChartLift Vp P jP) :
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P ^ r₀ =
      (untiltNorm Vp (jP (Dc.C.definingEquation p)) (jP (∏ i, Dc.C.coord i ^ Dc.C.α i)) : ℝ) := by
  classical
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  obtain ⟨e, s, φ, hB⟩ := hstd.1
  have hstd' := hstd
  obtain ⟨-, -, -, -, -, -, -, hW, -⟩ := hstd'
  obtain ⟨-, -, -, -, -, hIM, hgen, -⟩ := hW
  have hVvar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  have hbound : ∀ a ∈ Dc.R, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha => ⟨hP.1 ⟨a, ha⟩, seminorm_le_one_of_isChartLift hC hP ⟨a, ha⟩⟩
  obtain ⟨hmem, -, -, hspan, hη⟩ := hP
  obtain ⟨R', hR'D, hc', -⟩ := LiftedIdealNormBounds.exists_mem_spec_isCenter_inv_mem hC P Dc.R hbound
  have hR'X : R' ∈ yy.tiltData.T.F.X := (yy.tiltData.T.chR Dc hDc).2.1 hR'D
  obtain ⟨-, -, -, hdom, -, -, -, -, hpiPull, -⟩ := yy.tiltData.clauses
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R' hR'X
  have hR₀V : R₀ ∈ V := by rw [yy.FV_X] at hR₀; exact hR₀
  have hr := LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P
  have hc₀ : IsCenter (LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P) R₀ := LiftedIdealNormBounds.isCenter_of_isRestriction hr hc' hsub hnon
  have huniq : ∀ R'' ∈ V, IsCenter (LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P) R'' → R'' = R₀ := fun R'' hR'' hc'' =>
    GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC hVvar _ hR'' hR₀V hc'' hc₀
  obtain ⟨m, hm, hTm⟩ := hIM.2.2 R₀ hR₀V
  have hmR : m ∈ R₀ := hm.1
  have e1 : untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P = P.seminorm (yy.tiltData.ι m) := by
    rw [LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy Tv hIM.1 P _ hr ⟨R', hR'X, hc'⟩,
      ClosedUnitBall.untiltIdealNorm_eq_seminorm_of_eq_spanIn (fun R hR => ⟨fun h => huniq R hR h, fun h => h ▸ hc₀⟩) hR₀V hTm hmR,
      LiftedIdealNormBounds.seminorm_eq_of_isRestriction hr]
  have hιm : yy.tiltData.ι m ∈ R' := hsub m hmR
  rw [e1, ← MoveInvariantSeminorm.seminorm_pow hC P (hc'.1 hιm), ← map_pow]
  have hπ₀ : pullback F.X F.π R₀ = spanIn R₀ {m ^ r₀} := hgen R₀ hR₀V m hTm
  have hX := hpiPull R' hR'X R₀ hR₀ hsub hnon
  rw [yy.FV_X, yy.FV_π, TiltChartMixedData.pullback_pullback_of_mem _ _ _ hR₀V, hπ₀, (yy.tiltData.T.chR Dc hDc).2.2 R' hR'D] at hX
  have hπR : ((Dc.πR : Dc.R) : yy.tiltData.Kh) ∈ R' := GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR'D Dc.πR.2
  have hveq : P.seminorm ((Dc.πR : Dc.R) : yy.tiltData.Kh) = P.seminorm (yy.tiltData.ι (m ^ r₀)) := by
    refine seminorm_eq_of_spanIn_eq_of_isCenter hC P hc' hπR (hsub _ (pow_mem hmR _)) ?_ ?_
    · apply spanIn_image_spanIn_subset yy.tiltData.ι hsub
      rw [← hX]
      exact Submodule.subset_span rfl
    · rw [hX]
      exact Submodule.subset_span ⟨m ^ r₀, Submodule.subset_span rfl, rfl⟩
  rw [← hveq, MoveInvariantSeminorm.seminorm_eq_untiltFieldNorm P (hmem Dc.πR), hη Dc.πR _ Dc.hπ.symm, MoveInvariantSeminorm.untiltFieldNorm_algebraMap_mk hC P.dist,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan.symm]
  rfl

theorem seminorm_le_untiltIdealNorm_liftIdeal (hC : UntiltFieldIsValued Vp) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) (Th : yy.tiltData.Kh) {Dc : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb}
    (hr : 1 ≤ r₀) (x : Fin Dc.n → Dc.R) (γ : Fin Dc.n → ℕ)
    (hx : ∀ l, Dc.ι (x l) = Ideal.Quotient.mk _ (Dc.C.coord l)) (hα : ∀ l, Dc.C.α l = r₀ * γ l)
    (u : Dc.R) (hu : IsUnit u) (hTh : Th = (u : yy.tiltData.Kh) * ∏ l, ((x l : Dc.R) : yy.tiltData.Kh) ^ γ l)
    {P : UntiltPoint Vp Λ yy.tiltData.Kh t} {jP : Dc.S →+* WittVector p O} (hP : Dc.IsChartLift Vp P jP)
    (hpow : untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P ^ r₀ =
      (untiltNorm Vp (jP (Dc.C.definingEquation p)) (jP (∏ i, Dc.C.coord i ^ Dc.C.α i)) : ℝ)) :
    P.seminorm Th ≤ untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P := by
  set y : Dc.R := ∏ l, x l ^ γ l with hy
  have hyc : ((y : Dc.R) : yy.tiltData.Kh) = ∏ l, ((x l : Dc.R) : yy.tiltData.Kh) ^ γ l := by
    simp [hy]
  have hmem := hP.1
  have hv : P.seminorm Th = P.seminorm (y : yy.tiltData.Kh) := by
    rw [hTh, ← hyc, GradedChartHypotheses.LiftSpecialization.seminorm_mul hC P (hmem u) (hmem y), seminorm_eq_one_of_isUnit_of_isChartLift hC hP hu, one_mul]
  have hι : Ideal.Quotient.mk _ (∏ i, Dc.C.coord i ^ Dc.C.α i) = Dc.ι (y ^ r₀) := by
    rw [map_pow, hy, map_prod, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [map_pow, hx l]
    rw [← pow_mul, hα l, mul_comm]
  have hv2 : P.seminorm (y : yy.tiltData.Kh) ^ r₀ = (untiltNorm Vp (jP (Dc.C.definingEquation p)) (jP (∏ i, Dc.C.coord i ^ Dc.C.α i)) : ℝ) := by
    rw [← seminorm_pow hC P (hmem y), ← Subalgebra.coe_pow, seminorm_eq_untiltNorm_of_isChartLift hC hP (y ^ r₀) _ hι,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq Vp hP.2.2.2.1.symm]
  have hT0 : 0 ≤ untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P := Real.sSup_nonneg (by
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P f)
  have e := (pow_left_inj₀ (n := r₀) (GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P Th) hT0 (by omega)).1 (by rw [hv, hv2, hpow])
  exact e.le

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
