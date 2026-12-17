import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ResidueFieldBaseRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UniformNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltMaxNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormalizedBlowupSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecializationCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure CompletionAndChartHypotheses (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] : Prop where
  fn : FiniteNormalization Λ
  nc : NormalCompletion Λ
  rc : ReducedCompletion Λ
  zl : ExistsZariskiChartWithRegularLogCoordsOfFaithful Λ
  zk : ExistsZariskiChartWithRegularLogCoordsOfFaithful κ

variable {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] {jj : ℕ}

structure DoubleChartHypotheses (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj) (red : Λ →+* κ)
    (D : DoubleChart p Λ K κ Kb) (T : Finset K) (Tb : Finset Kb) : Prop where
  ch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R
  sub : spec D.R ⊆ F.X
  chb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb
  subb : spec D.Rb ⊆ Fb.X
  surj : Function.Surjective red
  rc : IsReductionCompatible V red D
  pi : ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}
  pib : ∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}
  snc : ∀ R ∈ spec D.R, IsSncAt (pullback F.X F.π) R
  sncb : ∀ R ∈ spec D.Rb, IsSncAt (pullback Fb.X Fb.π) R
  mp : D.IsMatchedWithPolyCondition V t T Tb

variable {V : PerfectCompleteValuation p O} {F : EquivariantBoundaryVariety Λ K jj} {Fb : EquivariantBoundaryVariety κ Kb jj} {red : Λ →+* κ} {D : DoubleChart p Λ K κ Kb} {T : Finset K}
  {Tb : Finset Kb}

noncomputable def untiltSide (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (h : DoubleChartHypotheses V t F Fb red D T Tb) : DoubleChartSide p D.C κ Λ K where
  R := D.R
  π := D.πR
  X := D.XR
  fch := D.toChartPresentation
  hX := D.hX
  hπ := D.hπ
  chart := h.ch
  T := T
  hT := h.mp.1
  hT0 := h.mp.2.2.1
  cosupp := h.mp.2.2.2.2.1
  F := trivialFrameOfPrincipal (baseRingProperties_of_finiteNormalization hB bx.fn) D.R h.ch D.πR (UntiltIntegralClosureOfNormBound.uniformizer_ne_zero hB D) (fun R' hR' => (isSncAt_congr (h.pi R' hR')).1 (h.snc R' hR'))
    p Fact.out (UntiltIntegralClosureOfNormBound.not_isUnit_p hB) (NormFunctionTransfer.exists_prime_eq_uniformizer_mul D)
  hFX := rfl
  hFπ := fun _ => rfl
  pe := rfl
  model := trivialFrameOfPrincipal_isBlowupModel _ _ _ _ _ _ _ _ _ _ T h.mp.1 h.mp.2.2.1 h.mp.2.2.2.2.1
  snc := fun R' hR' => (isSncAt_congr (((baseRingProperties_of_finiteNormalization hB bx.fn).idls.pull_self (EquivariantBoundaryVariety.var _) (EquivariantBoundaryVariety.idl _) hR').trans (h.pi R' hR').symm)).2
    (h.snc R' hR')
  b0 := baseRingProperties_of_finiteNormalization hB bx.fn
  bor := Or.inl ⟨inferInstance, κ, inferInstance, inferInstance, red₀, e, m, s₀, t, φ, hB⟩
  pne := Or.inl (UntiltIntegralClosureOfNormBound.p_ne_zero hB)
  nn := fun R' hR' a ha => by
    obtain ⟨z, hz⟩ := NormFunctionTransfer.exists_eq_uniformizer_mul_of_not_isUnit D a ha
    exact Submodule.mem_span_singleton.2 ⟨⟨z, ((baseRingProperties_of_finiteNormalization hB bx.fn).base.spec_iff.1 hR').2.1 z.2⟩, by rw [hz, mul_comm]; rfl⟩
  existsStrictChart := bx.zl
  delta := ⟨_, fun R' hR' hc => LogPrincipalizationOfFrames.dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB K R' hR' fun c hc' => hc c hc'⟩
  red := red₀
  red_surj := hB.red_surj
  red_ker := fun c => by rw [← RingHom.mem_ker, hB.red_ker]; rfl
  ncompl := bx.nc
  rcompl := bx.rc

noncomputable def tiltSide (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (h : DoubleChartHypotheses V t F Fb red D T Tb) :
    DoubleChartSide p (tiltChart D.C) κ κ Kb where
  R := D.Rb
  π := D.πRb
  X := D.XRb
  fch := D.toTiltChartPresentation
  hX := fun i hi => congrArg (Ideal.quotEquivOfEq (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])) (D.hXb i hi)
  hπ := congrArg (Ideal.quotEquivOfEq (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])) D.hπb
  chart := h.chb
  T := Tb
  hT := h.mp.2.1
  hT0 := h.mp.2.2.2.1
  cosupp := h.mp.2.2.2.2.2.1
  F := trivialFrameOfPrincipal (baseRingProperties_residueField hB) D.Rb h.chb D.πRb (TiltIntegralClosureOfNormBound.tiltUniformizer_ne_zero D) (fun R' hR' => (isSncAt_congr (h.pib R' hR')).1 (h.sncb R' hR'))
    p Fact.out (by rw [CharP.cast_eq_zero]; exact not_isUnit_zero)
    ⟨0, by rw [← map_natCast (algebraMap κ Kb), CharP.cast_eq_zero, map_zero]; simp⟩
  hFX := rfl
  hFπ := fun _ => rfl
  pe := rfl
  model := trivialFrameOfPrincipal_isBlowupModel _ _ _ _ _ _ _ _ _ _ Tb h.mp.2.1 h.mp.2.2.2.1 h.mp.2.2.2.2.2.1
  snc := fun R' hR' => (isSncAt_congr (((baseRingProperties_residueField hB).idls.pull_self (EquivariantBoundaryVariety.var _) (EquivariantBoundaryVariety.idl _) hR').trans (h.pib R' hR').symm)).2
    (h.sncb R' hR')
  b0 := baseRingProperties_residueField hB
  bor := Or.inr ⟨Field.toIsField κ, CharP.cast_eq_zero κ p, e, _, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing _).1 hB.pbasis⟩
  pne := Or.inr (CharP.cast_eq_zero κ p)
  nn := fun R' _ a ha => by
    have e : algebraMap κ Kb a = 0 := by rw [not_ne_iff.1 (mt Ne.isUnit ha), map_zero]
    exact (show algebraMap κ Kb a ∈ spanIn R' {(D.πRb : Kb)} from e ▸ Submodule.zero_mem _)
  existsStrictChart := bx.zk
  delta := ⟨_, fun R' hR' _ => dimAddPDegreeEq_of_isChartPoint hB Kb R' hR'⟩
  red := RingHom.id κ
  red_surj := Function.surjective_id
  red_ker := fun c => by simp
  ncompl := normalCompletion_residueField hB bx.nc
  rcompl := reducedCompletion_residueField hB bx.rc

section
variable {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem pullback_eq_boundaryIdeal_of_mem_blowupModel (sd : DoubleChartSide p C κ k L) {j : ℕ} (G : EquivariantBoundaryVariety k L j) (hsub : spec sd.R ⊆ G.X)
    (hpi : ∀ R ∈ spec sd.R, pullback G.X G.π R = spanIn R {(sd.π : L)}) (po : sd.HasCenters V) {R' : Subalgebra k L} (hR' : R' ∈ sd.blowupModel) :
    pullback G.X G.π R' = sd.boundaryIdeal R' := by
  obtain ⟨hl, R₀, hR₀, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup sd.b0 hR'
  rw [po.pi R' hR', pullback_eq_spanIn_of_dominates sd.b0 G.var (hsub hR₀) hl hd ((sd.b0.idls.pull_self G.var G.idl (hsub hR₀)).symm.trans (hpi R₀ hR₀))]

theorem isDistinguished_definingEquation {j : S →+* WittVector p O} (hj : LiesOnChart V C j) : IsDistinguished V (j (C.definingEquation p)) :=
  hj.elim fun τ₀ h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ₀ h

theorem apply_uniformizer_ne_zero_of_hasValuesOf (sd : DoubleChartSide p C κ k L) {j : S →+* WittVector p O} {w : LocalSeminorm k L} (hj : LiesOnChart V C j) (hw : sd.HasValuesOf V w j) :
    w.v sd.π ≠ 0 := by
  rw [hw.2 sd.π C.monomial sd.hπ.symm]
  exact_mod_cast hj.elim fun _ h => untiltNorm_monomial_ne_zero_of_isLift V h (isDistinguished_definingEquation hj)

theorem isCenter_of_isCenter_of_valuation_lt_iff (sd : DoubleChartSide p C κ k L) (hG : GradingProperties k) (po : sd.HasCenters V) {j j' : S →+* WittVector p O} {w w' : LocalSeminorm k L}
    {R' : Subalgebra k L}
    (hj : LiesOnChart V C j) (hj' : LiesOnChart V C j') (hw : sd.HasValuesOf V w j) (hw' : sd.HasValuesOf V w' j')
    (h1 : ∀ (d : ℕ) (h : L), h ∈ sd.R → h ∈ idealIntegralClosure sd.R ((Submodule.span sd.R (sd.T : Set L) ^ d : Submodule sd.R L) : Set L) →
      w.v h < (⨆ f ∈ sd.T, w.v f) ^ d → w'.v h < (⨆ f ∈ sd.T, w'.v f) ^ d)
    (h2 : ∀ (d : ℕ) (h : L), h ∈ sd.R → h ∈ idealIntegralClosure sd.R ((Submodule.span sd.R (sd.T : Set L) ^ d : Submodule sd.R L) : Set L) →
      w'.v h < (⨆ f ∈ sd.T, w'.v f) ^ d → w.v h < (⨆ f ∈ sd.T, w.v f) ^ d) (hc : sd.IsCenter V j R') : sd.IsCenter V j' R' := by
  obtain ⟨R'', hc', -⟩ := po.cen j' hj'
  have b := sd.b0
  have key := CenterLeIffTiltCenterLeOnChart.le_iff_forall_seminorm_lt_of_mem_normalizedBlowup b.base hG b.var b.normalizedBlowupProperties b.valuation_point
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesSpecializationCriterion_of_modelProperties k b.base b.var b.idls b.icl b.normalizedBlowupProperties b.valuation_point b.model) sd.F sd.R sd.π sd.T sd.chart sd.hFX.ge
    (fun R hR => (b.idls.pull_self sd.F.var sd.F.idl (sd.hFX.ge hR)).trans (sd.hFπ R)) sd.π.2 sd.hT sd.hT0 sd.cosupp
  have c1 := po.any j R' w hj hc hw
  have c2 := po.any j' R'' w' hj' hc' hw'
  rwa [le_antisymm ((key w' w R'' R' hc'.1 c2 hc.1 c1 (apply_uniformizer_ne_zero_of_hasValuesOf sd hj' hw') (apply_uniformizer_ne_zero_of_hasValuesOf sd hj hw)).2 h2)
    ((key w w' R' R'' hc.1 c1 hc'.1 c2 (apply_uniformizer_ne_zero_of_hasValuesOf sd hj hw) (apply_uniformizer_ne_zero_of_hasValuesOf sd hj' hw')).2 h1)]

theorem ite_normAt_prod_pos_and_le_one {j : S →+* WittVector p O} (hj : LiesOnChart V C j) {r₀ : ℕ} {γ : Fin n → ℕ} {I : Finset (Fin n)}
    (hI : 2 * I.card + 1 ≤ r₀)
    (hα : ∀ i, C.α i = r₀ * γ i) (i : Fin n) : 0 < (if i ∈ I then (normAt V C j (∏ l, C.coord l ^ γ l) : ℝ) else 1) ∧
      (if i ∈ I then (normAt V C j (∏ l, C.coord l ^ γ l) : ℝ) else 1) ≤ 1 := by
  split_ifs
  · have hd := isDistinguished_definingEquation hj
    have h0 := hj.elim fun _ h => untiltNorm_monomial_ne_zero_of_isLift V h hd
    rw [show ∏ i, C.coord i ^ C.α i = (∏ l, C.coord l ^ γ l) ^ r₀ by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by rw [hα, mul_comm, pow_mul], map_pow, untiltNorm_pow V hd] at h0
    exact ⟨by exact_mod_cast pos_iff_ne_zero.2 fun h => h0 (by rw [show untiltNorm V _ _ = 0 from h, zero_pow (by omega)]),
      by exact_mod_cast ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd).2.2.2.2.2.1 _⟩
  · exact ⟨one_pos, le_rfl⟩

theorem normAt_tiltChart_eq_v_comp (j : S →+* WittVector p O) (s : S) :
    normAt V (tiltChart C) j s = V.v ((WittVector.constantCoeff).comp j s) := by
  rw [normAt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance.tiltChart_definingEquation, map_natCast, untiltNorm_p]; rfl

theorem isTiltPoint_comp_of_liesOnChart_tiltChart {j : S →+* WittVector p O} (hj : LiesOnChart V (tiltChart C) j) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C ((WittVector.constantCoeff).comp j) := by
  obtain ⟨τ₀, h⟩ := hj
  have e := untiltNorm_monomial_of_isLift V h (isDistinguished_p V)
  rw [untiltNorm_p] at e
  have e' : V.v (boundaryMonomialAt C ((WittVector.constantCoeff).comp j)) = V.v (∏ i, τ₀ i ^ C.α i) := by
    rw [← show _ = V.v (∏ i, τ₀ i ^ C.α i) from e]; simp [boundaryMonomialAt, map_prod, map_pow]
  exact ⟨fun h0 => h.2.1 (V.eq_zero _ (e'.symm.trans (by rw [h0, map_zero]))), e' ▸ h.2.2⟩

theorem inPolydisc_tiltChart_iff (j j' : S →+* WittVector p O) (ρ : Fin n → ℝ) :
    InOpenPolydiscUntilt (V := V) (tiltChart C) j j' ρ ↔
      InOpenPolydiscTilt (V := V) C ((WittVector.constantCoeff).comp j) ((WittVector.constantCoeff).comp j') ρ := by
  refine and_congr (isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl j j') (forall_congr' fun i => ?_)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance.tiltChart_definingEquation, map_natCast, untiltNorm_p, untiltNorm_p, map_sub]; rfl

theorem exists_liesOnChart_tiltChart_comp_eq {τ : S →+* O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) :
    ∃ j, LiesOnChart V (tiltChart C) j ∧ (WittVector.constantCoeff).comp j = τ := by
  obtain ⟨j, hj, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S C τ
  exact ⟨j, ⟨_, (teichmullerLiftIsChartLift V n S C τ j h hj).1⟩, hj.1⟩

end

variable (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (h : DoubleChartHypotheses V t F Fb red D T Tb)

theorem untiltSide_hasValuesOf_of_liesOver {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} {w : LocalSeminorm Λ K} (hP : D.IsChartLift V P j) (hw : P.LiesOver w) :
    (untiltSide hB bx h).HasValuesOf V w j :=
  ⟨fun x hx => hw.1 ▸ hP.1 ⟨x, hx⟩, fun a s hs => (hw.2 _).trans (NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP a s hs)⟩

theorem mk_eq_inclusion_iff {s : D.S} {a : D.Rb} : Ideal.Quotient.mk _ s = D.toTiltChartPresentation.ι a ↔ Ideal.Quotient.mk _ s = D.ιb a :=
  ⟨fun e => (Ideal.quotEquivOfEq (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])).injective e,
    fun e => congrArg (Ideal.quotEquivOfEq (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.tiltChart_definingEquation])) e⟩

theorem tiltSide_hasValuesOf_of_liesOver {τP : TiltPoint V κ Kb} {j : D.S →+* WittVector p O} {w : LocalSeminorm κ Kb}
    (hP : D.IsChartForm V τP ((WittVector.constantCoeff).comp j)) (hw : τP.LiesOver w) :
    (tiltSide hB bx h).HasValuesOf V w j :=
  ⟨fun x hx => hw.1 ▸ hP.1 ⟨x, hx⟩, fun a s hs => (hw.2 _).trans
    ((NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP _ hP a s (mk_eq_inclusion_iff.1 hs)).trans (congrArg _ (normAt_tiltChart_eq_v_comp j s).symm))⟩

include hB in
theorem exists_over_untiltPoint (P : UntiltPoint V Λ K t) : ∃ w, P.LiesOver w := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.untiltPointHasSeminorm Λ hB K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P

theorem exists_over_tiltPoint {τP : TiltPoint V κ Kb} {τ : D.S →+* O} (hP : D.IsChartForm V τP τ) : ∃ w, τP.LiesOver w :=
  NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP (NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τP τ hP)

include hB in
theorem exists_untiltPoint_isChartLift (hAC : MonicPolynomialsHaveRoots V) {j : D.S →+* WittVector p O} (hj : LiesOnChart V D.C j) : ∃ P : UntiltPoint V Λ K t, D.IsChartLift V P j :=
  hj.elim fun τ₀ h' => existsUntiltPointOfLift_of_untiltNormIsValuation V Λ K κ Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC D j τ₀ h' (isDistinguished_definingEquation hj)

theorem exists_tiltPoint_isChartForm {j : D.S →+* WittVector p O} (hj : LiesOnChart V (tiltChart D.C) j) :
    ∃ τP : TiltPoint V κ Kb, D.IsChartForm V τP ((WittVector.constantCoeff).comp j) :=
  existsTiltPointOfChartPoint V Λ K κ Kb D _ (isTiltPoint_comp_of_liesOnChart_tiltChart hj)

theorem isCenterOfUntiltPointIn_iff_untiltSide_isCenter (po : (untiltSide hB bx h).HasCenters V) {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hP : D.IsChartLift V P j)
    (R' : Subalgebra Λ K) :
    IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) fun R => spanIn R (T : Set K)) P R' ↔ (untiltSide hB bx h).IsCenter V j R' :=
  ⟨fun ⟨a, w, hw, c⟩ => ⟨a, w, untiltSide_hasValuesOf_of_liesOver hB bx h hP hw, c⟩, fun c => (exists_over_untiltPoint hB P).elim fun w hw =>
    ⟨c.1, w, hw, po.any j R' w hP.2.1 c (untiltSide_hasValuesOf_of_liesOver hB bx h hP hw)⟩⟩

theorem isCenterOfTiltPointIn_iff_tiltSide_isCenter (po : (tiltSide hB bx h).HasCenters V) {τP : TiltPoint V κ Kb} {j : D.S →+* WittVector p O} (hj : LiesOnChart V (tiltChart D.C) j)
    (hP : D.IsChartForm V τP ((WittVector.constantCoeff).comp j)) (R' : Subalgebra κ Kb) :
    IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) fun R => spanIn R (Tb : Set Kb)) τP R' ↔ (tiltSide hB bx h).IsCenter V j R' :=
  ⟨fun ⟨a, w, hw, c⟩ => ⟨a, w, tiltSide_hasValuesOf_of_liesOver hB bx h hP hw, c⟩, fun c => (exists_over_tiltPoint hP).elim fun w hw =>
    ⟨c.1, w, hw, po.any j R' w hj c (tiltSide_hasValuesOf_of_liesOver hB bx h hP hw)⟩⟩

theorem iSup_eq_untiltMaxNorm_of_untiltSide_hasValuesOf {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} {w : LocalSeminorm Λ K} (hP : D.IsChartLift V P j)
    (hw : (untiltSide hB bx h).HasValuesOf V w j) :
    ⨆ f ∈ T, w.v f = untiltMaxNorm P T :=
  iSup_congr fun f => iSup_congr fun hf => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, h.mp.1 f hf⟩)
    exact (hw.2 ⟨f, h.mp.1 f hf⟩ s hs).trans (NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hP ⟨f, h.mp.1 f hf⟩ s hs).symm

theorem iSup_eq_tiltMaxNorm_of_tiltSide_hasValuesOf {τP : TiltPoint V κ Kb} {j : D.S →+* WittVector p O} {w : LocalSeminorm κ Kb}
    (hP : D.IsChartForm V τP ((WittVector.constantCoeff).comp j))
    (hw : (tiltSide hB bx h).HasValuesOf V w j) : ⨆ f ∈ Tb, w.v f = tiltMaxNorm τP Tb :=
  iSup_congr fun f => iSup_congr fun hf => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, h.mp.2.1 f hf⟩)
    exact (hw.2 ⟨f, h.mp.2.1 f hf⟩ s (mk_eq_inclusion_iff.2 hs)).trans
      ((congrArg _ (normAt_tiltChart_eq_v_comp j s)).trans (NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP _ hP ⟨f, h.mp.2.1 f hf⟩ s hs).symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
