import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.JacobianNormCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.NewtonLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.UnitAwayRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogCoordinatesOfMonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsPartOfRegularSystemOfParameters)
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {b : Bool} {Co Cs : StrictLogChart p n S}
variable {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]
  [FaithfulSMul ko Ko] [FaithfulSMul ks Ks] {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks}

theorem DoubleChartSide.isNormalVariety_blowupModel (sd : DoubleChartSide p Cs κ ks Ks) : IsNormalVariety sd.blowupModel :=
  (sd.b0.normalizedBlowupProperties.var (sd.b0.var.spec_var sd.chart)
    (sd.b0.idls.loc fun _ hR' => ⟨sd.R, sd.T, sd.chart, hR', ⟨sd.hT, fun _ _ => rfl⟩, sd.hT0⟩)).1

omit [FaithfulSMul ks Ks] in
theorem isSncAtCenterOfCorresponding_of_existsLocalIsoAtCenters (hbr : ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs →
    HasLocalIsoAtCenters V b so ss Ro Rs) : IsSncAtCenterOfCorresponding V b so ss := by
  intro jo js Ro Rs h ho hs hsnc
  obtain ⟨sc, -, rd, -, _, _, _, ρz, s, ι, x0, -, -, -, -, -, hι, hx, -, hπ⟩ := hbr jo js Ro Rs h ho hs hsnc
  obtain ⟨C, hC, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogCoordinatesOfMonomialGenerator.exists_logCoordinates_of_monomial_generator so.boundaryIdeal Ro s x0 _ hx (fun l => sc.C'.α_pos _ ((hι _).2 ⟨l, rfl⟩)) hπ
  exact ⟨C, hC⟩

theorem exists_localization_hom_untiltRing_of_normAt_eq_one {S' : Type u} [CommRing S'] {C' : StrictLogChart p n S'} {z : Ideal S'} [(quotientPrime C' z).IsPrime]
    {j : S' →+* WittVector p O} (hj : LiesOnChart V C' j) (h : ∀ s ∉ z, normAt V C' j s = 1) :
    ∃ η : Localization.AtPrime (quotientPrime C' z) →+* UntiltRing V (j (C'.definingEquation p)),
      ∀ s, η (algebraMap (ChartQuotient C') _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (j s) := by
  let e : ChartQuotient C' →+* UntiltRing V (j (C'.definingEquation p)) := Ideal.quotientMap _ j (by
    rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_span_singleton_self _)
  refine ⟨IsLocalization.lift (M := (quotientPrime C' z).primeCompl) (g := e) fun ⟨y, hy⟩ => ?_, fun s => IsLocalization.lift_eq _ _⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨w, hw⟩ := (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.2.2.1 1 (j s)
    ((untiltNorm_one V hj.isDistinguished_definingEquation).trans (h s fun hs => hy (Ideal.mem_map_of_mem _ hs)).symm).le
  exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ w) ((Ideal.Quotient.eq.2 hw).symm)

theorem normAt_eq_one_of_isNear {S' : Type u} [CommRing S'] {C' : StrictLogChart p n S'} {j j' : S' →+* WittVector p O} (hj : LiesOnChart V C' j)
    (hj' : LiesOnChart V C' j') (h : IsNear V C' j j') {s : S'} (hs : normAt V C' j s = 1) : normAt V C' j' s = 1 := by
  obtain ⟨ϖ, h1, h2⟩ := h
  obtain ⟨hT, -, -, hle, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ hj'.isDistinguished_definingEquation
  have e : untiltNorm V (j' (C'.definingEquation p)) (j s) = 1 := by
    by_contra hn
    have h3 := v_constantCoeff_lt_one_of_untiltNorm_lt_one V hj'.isDistinguished_definingEquation (lt_of_le_of_ne ((ChartDistanceProperties.untiltNormIsValuation V _ hj'.isDistinguished_definingEquation).2.2.2.2.2.1 _) hn)
    have h4 : untiltNorm V (j (C'.definingEquation p)) (j s - WittVector.teichmuller p (WittVector.constantCoeff (j s))) < 1 :=
      (((ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.2.2.2.2.2).trans_le' (by
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (show j s - WittVector.teichmuller p (WittVector.constantCoeff (j s)) ∈
          Ideal.span {(p : WittVector p O)} from mem_span_of_untiltNorm_eq_zero V (isDistinguished_p V) (by
            rw [untiltNorm_p, map_sub, show WittVector.constantCoeff (WittVector.teichmuller p (WittVector.constantCoeff (j s))) =
              WittVector.constantCoeff (j s) from WittVector.teichmuller_coeff_zero p _, sub_self, map_zero]))
        rw [← hy, (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.1]
        exact mul_le_of_le_one_left' ((ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.1 _)))
    have h5 := (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.1 (j s - WittVector.teichmuller p (WittVector.constantCoeff (j s)))
      (WittVector.teichmuller p (WittVector.constantCoeff (j s)))
    rw [sub_add_cancel, (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).1] at h5
    exact absurd (h5.trans_lt (max_lt h4 h3)) (by rw [show untiltNorm V _ (j s) = 1 from hs]; exact lt_irrefl _)
  have h3 : untiltNorm V (j' (C'.definingEquation p)) (j' s - j s) ≤ V.v ϖ := (hle _ _).2 (by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h2 s)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.comp_apply, ← map_sub, ← map_mul, Ideal.Quotient.eq] at hy
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hy
    exact Ideal.mem_span_pair.2 ⟨y, -x, by linear_combination -hx⟩)
  exact (untiltNorm_eq_of_sub_lt hj'.isDistinguished_definingEquation (e ▸ h3.trans_lt h1)).trans e

theorem normAt_coord_eq_of_chartDistance_lt_one {S' : Type u} [CommRing S'] {C' : StrictLogChart p n S'} {j j' : S' →+* WittVector p O} (hj : LiesOnChart V C' j)
    (hj' : LiesOnChart V C' j') (h : chartDistance V C' j j' < 1) {i : Fin n} (hi : i ∈ C'.xs) : normAt V C' j' (C'.coord i) = normAt V C' j (C'.coord i) := by
  obtain ⟨τ, a⟩ := id hj
  have h1 := (Finset.le_sup (f := fun i => untiltNorm V (j' (C'.definingEquation p)) (j' (C'.coord i) - j (C'.coord i)) / untiltNorm V (j' (C'.definingEquation p)) (j (C'.logFactor i)))
    (Finset.mem_univ i)).trans_lt h
  rw [div_lt_one (pos_iff_ne_zero.2 (untiltNorm_logFactor_ne_zero V a hj'.isDistinguished_definingEquation i)), show C'.logFactor i = C'.coord i by simp [StrictLogChart.logFactor, hi]] at h1
  exact (untiltNorm_eq_of_sub_lt hj'.isDistinguished_definingEquation h1).trans ((untiltNorm_coord_of_isLift V a hj'.isDistinguished_definingEquation hi).trans (untiltNorm_coord_of_isLift V a hj.isDistinguished_definingEquation hi).symm)

omit [FaithfulSMul ko Ko] in
theorem isPartOfRegularSystemOfParameters_coord_of_isSncAt (ps : ss.HasCenters V) {Rs : Subalgebra ks Ks} (sc : LogLiftChart ss Rs) (hsnc : IsSncAt ss.boundaryIdeal Rs) {s : ℕ} {ι : Fin s → Fin n}
    (hinj : Function.Injective ι) (hι : ∀ l, l ∈ sc.C'.xs ↔ ∃ i, ι i = l) (hle : sc.A' ≤ Rs) :
    ∃ (_ : IsRegularLocalRing Rs), IsPartOfRegularSystemOfParameters (fun i => Subalgebra.inclusion hle (sc.x' (ι i))) ∧
      ss.boundaryIdeal Rs = spanIn Rs {((∏ i, Subalgebra.inclusion hle (sc.x' (ι i)) ^ sc.C'.α (ι i) : Rs) : Ks)} := by
  classical
  have hb := ss.b0.base
  have hW := sc.sub sc.mem
  obtain ⟨_, hreg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal ss.b0.sncReg (spec sc.A') ss.boundaryIdeal Rs (ss.b0.var.spec_var sc.chart) sc.mem
    (ss.b0.idls.loc fun R' hR' => ⟨sc.A', {(ss.π : Ks)}, sc.chart, hR',
      ⟨Set.singleton_subset_iff.2 (sc.le ss.π.2), fun R'' h => ps.pi R'' (sc.sub h)⟩, _, rfl, fun h0 => by
        exact LogLiftAtBoundaryPoint.generator_ne_zero Cs ss.fch (Subtype.ext h0)⟩) ⟨hsnc, _, ps.pi Rs hW⟩
  refine ⟨hreg, ?_, ?_⟩
  · have hpz : (p : sc.S') ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
    have hxz : sc.C'.monomial ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
    obtain ⟨-, -, hz, _, hr⟩ := chartEquationQuotientIsRegularComplete (FlatnessAndRegularity.kunzRegularity.{u} p) n sc.S' sc.C' sc.C'.g sc.z hpz hxz
    have hm : ∀ i, ι i ∈ sc.C'.xs := fun i => (hι _).2 ⟨i, rfl⟩
    have h1 := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff _).1 (hr s ι hinj fun i => ⟨hm i, (sc.hz _ _ (sc.hx _).symm).2 (sc.small _ (hm i))⟩)
    obtain ⟨q, _, hq, -, hloc⟩ := hb.atPrime hle sc.mem
    let _ : Algebra sc.A' Rs := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have hmem : ∀ a : sc.A', sc.familyProperties.ι a ∈ quotientPrime sc.C' sc.z ↔ a ∈ q := fun a => by
      obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι a)
      rw [hq, ← sc.hz a s' hs', ← hs', ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 (definingEquation_mem_of_mem _ _ hpz hxz))]
    have : (quotientPrime sc.C' sc.z).IsPrime := hz
    let ψ : Rs →+* Localization.AtPrime (quotientPrime sc.C' sc.z) := IsLocalization.lift (M := q.primeCompl)
      (g := (algebraMap (ChartQuotient sc.C') _).comp sc.familyProperties.ι) fun y =>
        IsLocalization.map_units _ (⟨_, fun h => y.2 ((hmem y).1 h)⟩ : (quotientPrime sc.C' sc.z).primeCompl)
    have hψ : ∀ a : sc.A', ψ (Subalgebra.inclusion hle a) = algebraMap (ChartQuotient sc.C') _ (sc.familyProperties.ι a) := fun a =>
      IsLocalization.lift_eq (M := q.primeCompl) _ a
    have hψm : (maximalIdeal Rs).map ψ ≤ maximalIdeal _ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q Rs, Ideal.map_map, Ideal.map_le_iff_le_comap]
      exact fun a ha => show ψ (Subalgebra.inclusion hle a) ∈ _ by
        rw [hψ]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).2 ((hmem a).2 ha)
    refine (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff _).2 ⟨fun i h => sc.small _ (hm i) ((hb.isU_iff _).2 h), fun c hc i hu => ?_⟩
    have h2 := Ideal.mem_map_of_mem ψ hc
    rw [Ideal.map_pow] at h2
    have h3 := Ideal.pow_right_mono hψm 2 h2
    simp only [map_sum, map_mul, hψ, sc.hx] at h3
    exact h1.2 _ h3 i (hu.map ψ)
  · rw [ps.pi Rs hW]
    have e : (∏ i, sc.x' i ^ sc.C'.α i) = ∏ i, sc.x' (ι i) ^ sc.C'.α (ι i) := by
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) fun l _ hl => by
        rw [sc.C'.α_zero l fun h => hl (by simpa using (hι l).1 h), pow_zero], Finset.prod_image fun _ _ _ _ h => hinj h]
    obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.1 (sc.pi.trans (congrArg (fun x => Ideal.span {x}) e))
    have hw' : (ss.π : Ks) * ((w : sc.A') : Ks) =
        ((∏ i, Subalgebra.inclusion hle (sc.x' (ι i)) ^ sc.C'.α (ι i) : Rs) : Ks) := by
      have := congrArg Subtype.val hw
      push_cast at this ⊢
      exact this
    rw [← hw']
    exact congrArg SetLike.coe (Submodule.span_singleton_smul_eq ((w.isUnit.map (Subalgebra.inclusion hle))) (ss.π : Ks) ▸
      congrArg _ (congrArg _ (mul_comm _ _)))

theorem existsSncCoordsWithEqualNorms_of_existsLocalIsoAtCenters (hAC : MonicPolynomialsHaveRoots V) (P : MatchedPair V b so ss) (po : so.HasCenters V) (ps : ss.HasCenters V)
    (hsp : ∀ Rs (sc : LogLiftChart ss Rs), PointsCorrespond V sc)
    (hbr : ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs → HasLocalIsoAtCenters V b so ss Ro Rs) :
    ExistsSncCoordsWithEqualNorms V b so ss := by
  intro jo js Ro Rs h ho hs hsnc
  obtain ⟨sc, jd, rd, rf, _, _, _, ρz, s, ι, x0, hρ, -, -, -, hinj, hι, hx, hx0, hπ⟩ := hbr jo js Ro Rs h ho hs hsnc
  have hm : ∀ i, ι i ∈ sc.C'.xs := fun i => (hι _).2 ⟨i, rfl⟩
  have hle : sc.A' ≤ Rs := (ss.b0.base.spec_iff.1 sc.mem).2.1
  obtain ⟨_, g1, g2⟩ := isPartOfRegularSystemOfParameters_coord_of_isSncAt ps sc hsnc hinj hι hle
  obtain ⟨C₁, c1, e1, d1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogCoordinatesOfMonomialGenerator.exists_logCoordinates_of_monomial_generator ss.boundaryIdeal Rs s _ _ g1 (fun l => sc.C'.α_pos _ (hm l)) g2
  obtain ⟨C₂, c2, e2, d2⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogCoordinatesOfMonomialGenerator.exists_logCoordinates_of_monomial_generator so.boundaryIdeal Ro s x0 _ hx (fun l => sc.C'.α_pos _ (hm l)) hπ
  refine ⟨C₁, C₂, e1.trans e2.symm, c1, c2, fun jo₂ js₂ wo ws R' h₂ hwo hws hc hR i => ?_⟩
  rw [d1, d2, Fin.cast_cast]
  generalize Fin.cast e1 i = l
  have hR' : R' ∈ spec sc.A' := ss.b0.base.trans sc.mem ((ss.b0.var.gen ss.isNormalVariety_blowupModel hs.1).2 ⟨hc.1, hR⟩)
  obtain ⟨js', a1, a2⟩ := (hsp _ sc).up js₂ R' h₂.2.1 hc hR'
  obtain ⟨jo', jp, b1, b2, b3, b4, b5⟩ := hasNearbyCorrespondingLift_of_jacobianData hAC P.tilt jd jo₂ js₂ js' h₂ a1 a2
  obtain ⟨-, -, -, -, hv⟩ := (hsp _ sc).down js' a1
  replace hv := hv ws (ps.congr _ _ ws h₂.2.1 (liesOver_comp_logLift sc.L a2) hws)
  have hcen := ps.any _ _ ws h₂.2.1 hc hws
  have hu : ∀ s' ∉ sc.z, normAt V (sc.twistedChart Co) jo' s' = 1 := fun s' hs' => by
    refine normAt_eq_one_of_isNear b3.1 b1 b4 (le_antisymm (normAt_le_one b3.1 _) (not_lt.1 fun hlt => ?_))
    obtain ⟨a, y, hy, hc'⟩ := MonomialUniformizer.exists_toQuotient_eq_sub_mem_completionIdeal sc.familyProperties s'
    have h1 : IsUnitIn Rs (a : Ks) := by
      by_contra hn; exact hs' (by simpa using add_mem (sc.ccz hc') ((sc.hz a y hy).2 hn))
    have h2 : normAt V sc.C' js' y = 1 := by
      exact_mod_cast (hv a y hy).symm.trans (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion.toFun_eq_one_of_isUnitIn hcen ⟨hR h1.1, h1.2.1, hR h1.2.2⟩)
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hc'
    obtain ⟨-, hmul, hadd, -, -, h1', -, -, -, -, hp⟩ := ChartDistanceProperties.untiltNormIsValuation V _ a1.isDistinguished_definingEquation
    have h3 : normAt V sc.C' js' (s' - y) < 1 := by
      rw [← hcd, normAt, map_add, map_mul, map_mul, map_natCast]
      exact (hadd _ _).trans_lt (max_lt (by rw [hmul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h1' _) zero_le hp)
        (by rw [hmul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h1' _) zero_le a1.normAt_monomial_lt_one))
    have h4 := untiltNorm_sub_le V a1.isDistinguished_definingEquation (js' s') (js' (s' - y))
    rw [← map_sub, sub_sub_cancel] at h4
    exact absurd (h4.trans_lt (max_lt ((b3.normAt_lt_one_iff jd.tilt' s').1 hlt) h3)) (by rw [show untiltNorm V _ (js' y) = 1 from h2]; simp)
  obtain ⟨η, hη⟩ := exists_localization_hom_untiltRing_of_normAt_eq_one b1 hu
  have hsp' : Ideal.span {jo' ((sc.twistedChart Co).definingEquation p)} = Ideal.span {jo₂ (Co.definingEquation p)} := b2.1
  let q : UntiltRing V (jo' ((sc.twistedChart Co).definingEquation p)) →+* UntiltRing V (jo₂ (Co.definingEquation p)) := (Ideal.quotEquivOfEq hsp').toRingHom
  have hq : ∀ x, untiltRingNorm V _ (q x) = untiltRingNorm V _ x := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (untiltRingNorm_mk V h₂.1.isDistinguished_definingEquation x).trans ((untiltNorm_congr V hsp'.symm x).trans (untiltRingNorm_mk V b1.isDistinguished_definingEquation x).symm)
  obtain ⟨-, -, -, hval, -⟩ := po.ofExt jo₂ rd.R₁ (q.comp (η.comp ((algebraMap (ChartQuotient (sc.twistedChart Co)) _).comp rd.ρ))) h₂.1 rd.chart
    rd.sub rd.le fun a ha s₁ hs₁ => by
      show q (η (algebraMap _ _ (rd.ρ (Subalgebra.inclusion rd.le a)))) = _
      rw [rd.compat a s₁ hs₁, hη]
      exact Ideal.Quotient.eq.2 (b2.2 s₁)
  replace hval : ∀ a : rd.R₁, wo.v a = untiltRingNorm V _ (η (algebraMap _ _ (rd.ρ a))) := fun a => (hval wo hwo a).trans (congrArg _ (hq _))
  obtain ⟨-, hRR, hfr⟩ := so.b0.base.spec_iff.1 rf.mem
  obtain ⟨a, ha, c, hc₁, hcu, e⟩ := hfr _ (x0 l).2
  obtain ⟨w, hw, ew⟩ := hx0 l
  have hc1 : wo.v c = 1 := by
    rw [hval ⟨c, hc₁⟩, ← hρ _ (hRR hc₁), untiltRingNorm_eq_one_of_isUnit V b1.isDistinguished_definingEquation ((((so.b0.base.isU_iff ⟨c, hRR hc₁⟩).1 hcu).map ρz).map η)]; rfl
  obtain ⟨R₂, hR₂, cR, -⟩ := po.ofExt jo₂ rd.R₁ (q.comp (η.comp ((algebraMap (ChartQuotient (sc.twistedChart Co)) _).comp rd.ρ))) h₂.1 rd.chart
    rd.sub rd.le fun a ha s₁ hs₁ => by
      show q (η (algebraMap _ _ (rd.ρ (Subalgebra.inclusion rd.le a)))) = _
      rw [rd.compat a s₁ hs₁, hη]
      exact Ideal.Quotient.eq.2 (b2.2 s₁)
  have hw1 : rd.R₁ ≤ wo.R := (so.b0.base.spec_iff.1 hR₂).2.1.trans (po.any _ _ wo h₂.1 cR hwo).1
  have hcw : IsUnitIn wo.R c := by by_contra hn; exact one_ne_zero (hc1.symm.trans ((wo.supp c (hw1 hc₁)).2 hn))
  have ex : (x0 l : Ko) * c = a := by rw [e, div_mul_cancel₀ _ hcu.2.1]
  have hxw : (x0 l : Ko) ∈ wo.R := by rw [e, div_eq_mul_inv]; exact mul_mem (hw1 ha) hcw.2.2
  have k1 : wo.v (x0 l) = wo.v a := by rw [← ex, wo.mul _ hxw _ (hw1 hc₁), hc1, mul_one]
  have k2 : ρz (x0 l) * algebraMap _ _ (rd.ρ ⟨c, hc₁⟩) = algebraMap _ _ (rd.ρ ⟨a, ha⟩) := by
    rw [← hρ _ (hRR hc₁), ← hρ _ (hRR ha), ← map_mul]; exact congrArg _ (Subtype.ext ex)
  have k3 : untiltRingNorm V _ (η (algebraMap _ _ (rd.ρ ⟨c, hc₁⟩))) = 1 := by exact_mod_cast (hval ⟨c, hc₁⟩).symm.trans hc1
  rw [k1, hval ⟨a, ha⟩, ← k2, map_mul, untiltRingNorm_mul V b1.isDistinguished_definingEquation, k3, mul_one, ew, map_mul, untiltRingNorm_mul V b1.isDistinguished_definingEquation,
    untiltRingNorm_eq_one_of_isUnit V b1.isDistinguished_definingEquation (hw.map η), mul_one, hη, untiltRingNorm_mk V b1.isDistinguished_definingEquation]
  refine (hv _ _ (sc.hx _).symm).trans (congrArg _ ?_)
  exact (b3.normAt_coord_eq_of_mem_logCoords jd.tilt' (hm l)).symm.trans (normAt_coord_eq_of_chartDistance_lt_one b3.1 b1 b5 (hm l)).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
