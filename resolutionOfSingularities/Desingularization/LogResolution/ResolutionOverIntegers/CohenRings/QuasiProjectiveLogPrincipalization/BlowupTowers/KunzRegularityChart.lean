import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartWithBallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftOfChartPointExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltPointInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SpanInIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ChartWithBallPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

theorem eq_of_coordinate_eq_coordinate_mul {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime] (hB : ChartAxioms Λ)
    (hK : KunzRegularity.{u} p) {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {R : Subalgebra Λ K} (hR : R ∈ spec c.A)
    {i i' : Fin c.n} (hα : c.C.α i ≠ 0) (hi : ¬ IsUnitIn R (c.xA i : K)) {d : K} (hd : d ∈ R)
    (e : (c.xA i' : K) = c.xA i * d) : i = i' := by
  by_contra hne
  obtain ⟨-, hAR, hloc⟩ := hB.spec_iff.1 hR
  obtain ⟨q, hq, hqU, -⟩ := hB.atPrime hAR hR
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc d hd
  have hxq : c.xA i ∈ q := (hqU _).2 hi
  have hxq' : c.xA i' ∈ q := (hqU _).2 fun h => hi ⟨hAR (c.xA i).2, fun h0 => h.2.1 (by rw [e, h0, zero_mul]), by
    have h0 : (c.xA i : K) ≠ 0 := fun h0 => h.2.1 (by rw [e, h0, zero_mul])
    have : (c.xA i : K)⁻¹ = a / b * (c.xA i' : K)⁻¹ := by
      rw [e, mul_inv, mul_left_comm, mul_inv_cancel₀ (fun h1 => h.2.1 (by rw [e, h1, mul_zero])), mul_one]
    rw [this]; exact R.mul_mem hd h.2.2⟩
  obtain ⟨Q, hQ, hrepQ, hFQ, htQ, -⟩ := exists_prime_over_of_coordinate_mem c hα q hxq
  have hpQ : (p : c.S) ∈ Q := by
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_natCast_eq_definingEquation_add_coord_mul p c.C hα
    rw [hw]; exact Q.add_mem hFQ (Q.mul_mem_right _ htQ)
  have hrt : ∀ s : c.A, quotientLift c (s * c.xA i') - quotientLift c s * c.C.coord i' ∈ Ideal.span {c.C.definingEquation p} := fun s => by
    rw [← Ideal.Quotient.eq, map_mul, mk_quotientLift, mk_quotientLift, map_mul, c.hx i']
  have htQ' : c.C.coord i' ∈ Q := by
    have h1 : quotientLift c (c.xA i') - c.C.coord i' ∈ Ideal.span {c.C.definingEquation p} := by rw [← Ideal.Quotient.eq, mk_quotientLift, c.hx i']
    simpa using Q.sub_mem ((hrepQ _).2 hxq') ((Ideal.span_singleton_le_iff_mem _).2 hFQ h1)
  have hm : quotientLift c ⟨b, hb⟩ * c.C.coord i' ∈ Ideal.span {(p : c.S), c.C.coord i} := by
    have h1 := (exists_eq_coordinate_mul_iff c hα (⟨b, hb⟩ * c.xA i')).1 ⟨⟨a, ha⟩, Subtype.ext (by
      push_cast; rw [e]; field_simp [hbU.2.1])⟩
    simpa using sub_mem h1 (span_definingEquation_le_span_p_coord c hα (hrt ⟨b, hb⟩))
  obtain ⟨v, w, hvw⟩ := Ideal.mem_span_pair.1 hm
  have hinj : Function.Injective ![i, i'] := by
    intro x y h; fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have hP : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters _ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK c.C Q ![i, i'] hinj hpQ (fun j => by fin_cases j <;> assumption)
  have h2 := ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff _).1 hP).2
    (fun j => algebraMap _ _ (![-v, -w, quotientLift c ⟨b, hb⟩] j)) (by
      have : ∑ j : Fin 3, ![-v, -w, quotientLift c ⟨b, hb⟩] j *
          (Fin.cases (p : c.S) (fun j => c.C.coord (![i, i'] j)) : Fin 3 → c.S) j = 0 := by
        rw [Fin.sum_univ_three]
        show -v * p + -w * c.C.coord i + quotientLift c ⟨b, hb⟩ * c.C.coord i' = 0
        rw [← hvw]; ring
      simp only [← map_mul]
      rw [← map_sum, this, map_zero]; exact zero_mem _) 2
  exact (hqU ⟨b, hb⟩).1 ((hrepQ _).1 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).1 h2)) hbU

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsChartWithBallPoints_of_kunzRegularity (hFN : FiniteNormalization Λ) (hK : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) (hZ : ExistsZariskiChartAt Λ)
    (hX : ChartPointExtendsAlongChartMap.{u}) : ExistsChartWithBallPoints Λ p κ red s t φ := by
  intro hD O _ _ _ Vp hAC _ K _ _ _ j F W V P R C hW hVW hsnc hP hRV hc hC
  classical
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨c, jj, τ, hRA, hL⟩ := existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap hZ hX Vp F.toEquivariantBoundaryVariety hD (FaithfulSMul.algebraMap_injective Λ K) F.pe F.algebraMap_mem_boundaryIdeal
    hAC V W hVW hsnc P hP R hRV hc
  have hAR : c.A ≤ R := (hB.spec_iff.1 hRA).2.1
  have h1 : ∀ l, Pi.single l (1 : ℤ) ∈ C.Q := fun l => (hC _).2 fun i => by
    by_cases h : i = l <;> simp [h]
  have hs1 : ∀ l, ((∏ i, C.e i ^ (Pi.single l (1 : ℤ) : Fin C.r → ℤ) i : Kˣ) : K) = C.boundaryEquation l := fun l => by
    rw [Finset.prod_eq_single l (fun i _ h => by simp [h]) (by simp)]; simp [LogCoordinates.boundaryEquation]
  let X : Fin C.r → R := fun l => ⟨C.boundaryEquation l, hs1 l ▸ C.mem _ (h1 l)⟩
  let Y : Fin c.n → R := fun i => ⟨c.xA i, hAR (c.xA i).2⟩
  have hXp : ∀ l, Prime (X l) := fun l => by
    obtain ⟨n1, n2⟩ := (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hD K _ R C ⟨_, c.chart, hRA⟩ hC).2.2 {l}
    simp only [boundaryStratumIdeal, Set.image_singleton, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton] at n1 n2
    refine ⟨fun h => (C.e l).ne_zero (congrArg Subtype.val h), fun h => n1 ?_, fun a b ⟨d, hd⟩ => ?_⟩
    · obtain ⟨d, hd⟩ := h.exists_left_inv
      exact ⟨d, (congrArg Subtype.val hd).symm⟩
    · exact (n2 a a.2 b b.2 ⟨d, (congrArg Subtype.val hd).trans (mul_comm _ _)⟩).imp
        (fun ⟨z, hz⟩ => ⟨z, Subtype.ext (hz.trans (mul_comm _ _))⟩) fun ⟨z, hz⟩ => ⟨z, Subtype.ext (hz.trans (mul_comm _ _))⟩
  have hYp : ∀ i, c.C.α i ≠ 0 → ¬ IsUnit (Y i) → Prime (Y i) := fun i hα hu => by
    obtain h | ⟨-, h0, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.logCoordIsUnitOrPrime_of_kunzRegularity hK Λ K p _ V c R hRA i hα
    · exact (hu ((hB.isU_iff (Y i)).1 h)).elim
    · exact ⟨fun h' => h0 (congrArg Subtype.val h'), hu, fun a b ⟨d, hd⟩ =>
        (h a a.2 b b.2 ⟨d, d.2, (congrArg Subtype.val hd).trans (mul_comm _ _)⟩).imp
          (fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, Subtype.ext (e.trans (mul_comm _ _))⟩)
          fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, Subtype.ext (e.trans (mul_comm _ _))⟩⟩
  obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
  have eX : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = ((∏ l, X l ^ (a₀ l).toNat : R) : K) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.coe_prod_zpow_eq_prod_pow_toNat C.e a₀ ((hC _).1 ha₀)]; push_cast; rfl
  have eY : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = ((∏ i, Y i ^ c.C.α i : R) : K) := by push_cast; rfl
  replace hrad := (congrArg (ToricExtension.radicalIn R) (c.pi R hRA)).symm.trans hrad
  rw [eX, eY] at hrad
  have self : ∀ g : R, (g : K) ∈ spanIn R {(g : K)} := fun g => Submodule.subset_span rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (∏ l, X l ^ (a₀ l).toNat) ∣ (∏ i, Y i ^ c.C.α i) ^ N := by
    have : ((∏ i, Y i ^ c.C.α i : R) : K) ∈ ToricExtension.radicalIn R (spanIn R {((∏ i, Y i ^ c.C.α i : R) : K)}) :=
      ⟨Subtype.prop _, 1, by rw [pow_one]; exact Submodule.subset_span (self _)⟩
    rw [hrad] at this
    obtain ⟨-, N, hN⟩ := this
    obtain ⟨d, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hN
    exact ⟨N, d, Subtype.ext (hd.trans (mul_comm _ _))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (∏ i, Y i ^ c.C.α i) ∣ (∏ l, X l ^ (a₀ l).toNat) ^ M := by
    have : ((∏ l, X l ^ (a₀ l).toNat : R) : K) ∈ ToricExtension.radicalIn R {((∏ l, X l ^ (a₀ l).toNat : R) : K)} :=
      ⟨Subtype.prop _, 1, by rw [pow_one]; exact self _⟩
    rw [← hrad] at this
    obtain ⟨-, M, hM⟩ := this
    unfold spanIn at hM
    rw [Submodule.span_span] at hM
    obtain ⟨d, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hM
    exact ⟨M, d, Subtype.ext (hd.trans (mul_comm _ _))⟩
  have hsm : ∀ i, i ∈ ChartDistance.vanishingLogCoordinates Vp c.C τ ↔ c.C.α i ≠ 0 ∧ ¬ IsUnit (Y i) := fun i => by
    rw [ChartDistance.vanishingLogCoordinates, Finset.mem_filter, ← hB.isU_iff, ← (hc.2 _ (Y i).2).2]
    refine ⟨fun h => ⟨Nat.one_le_iff_ne_zero.1 (c.C.α_pos i h.1), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_coordinate_eq_v_of_isChartLift hL h.1).trans_lt (by exact_mod_cast h.2)⟩, fun h => ?_⟩
    have hi : i ∈ c.C.xs := by_contra fun hn => h.1 (c.C.α_zero i hn)
    exact ⟨hi, by exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_coordinate_eq_v_of_isChartLift hL hi).symm.trans_lt h.2⟩
  have hex : ∀ l, ∃ i, (c.C.α i ≠ 0 ∧ ¬ IsUnit (Y i)) ∧ Associated (X l) (Y i) := fun l => by
    have hl : (a₀ l).toNat ≠ 0 := by
      obtain ⟨n, hn⟩ := hint _ (h1 l)
      have := (hC _).1 hn l
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at this
      intro h0
      have : a₀ l = 0 := le_antisymm (Int.toNat_eq_zero.1 h0) ((hC _).1 ha₀ l)
      simp_all
    obtain ⟨i, -, hi⟩ := ((hXp l).dvd_finsetProd_iff _).1 ((hXp l).dvd_of_dvd_pow
      (((dvd_pow_self _ hl).trans (Finset.dvd_prod_of_mem (fun l => X l ^ (a₀ l).toNat) (Finset.mem_univ l))).trans hN))
    have hα : c.C.α i ≠ 0 := fun h => (hXp l).not_unit (isUnit_of_dvd_one (by simpa [h] using hi))
    have hd := (hXp l).dvd_of_dvd_pow hi
    have hu : ¬ IsUnit (Y i) := fun h => (hXp l).not_unit (isUnit_of_dvd_unit hd h)
    exact ⟨i, ⟨hα, hu⟩, (hXp l).associated_of_dvd (hYp i hα hu) hd⟩
  choose ee hee hass using hex
  refine ⟨c, jj, τ, ee, hRA, hL, fun l l' h => ?_, fun l => (hsm _).2 (hee l), fun i hi => ?_, fun l => ?_,
    fun J hJ ε ψ hb => ?_⟩
  · obtain ⟨w, hw⟩ := (hass l').trans (h ▸ (hass l).symm)
    have := C.inj _ (h1 l) _ (h1 l') (w : R) ((hB.isU_iff _).2 w.isUnit) (by
      rw [hs1, hs1]; exact (congrArg Subtype.val hw).symm.trans (mul_comm _ _))
    by_contra hne
    simpa [Pi.single_apply, hne] using congrFun this l
  · obtain ⟨hα, hu⟩ := (hsm i).1 hi
    obtain ⟨l, -, hl⟩ := ((hYp i hα hu).dvd_finsetProd_iff _).1 ((hYp i hα hu).dvd_of_dvd_pow
      (((dvd_pow_self _ hα).trans (Finset.dvd_prod_of_mem (fun i => Y i ^ c.C.α i) (Finset.mem_univ i))).trans hM))
    obtain ⟨d, hd⟩ := ((hYp i hα hu).dvd_of_dvd_pow hl).trans (hass l).dvd
    exact ⟨l, (eq_of_coordinate_eq_coordinate_mul hB (hK p) c hRA hα (fun h => hu ((hB.isU_iff (Y i)).1 h)) d.2 (congrArg Subtype.val hd)).symm⟩
  · obtain ⟨w, hw⟩ := (hass l).symm
    exact ⟨(w : R), (hB.isU_iff _).2 w.isUnit, (congrArg Subtype.val hw).symm.trans (mul_comm _ _)⟩
  · obtain ⟨Q, hQ, -, hLQ, -⟩ := EvaluationAtCenter.exists_untiltPoint_inUnitBall_of_isOpenUnitBallPoint hCy hL hJ (ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ c.C jj τ hL.2.1) hb
    refine ⟨Q, hLQ, hQ, ?_⟩
    obtain ⟨R', hR', hsg, -⟩ := hQ
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SeparatedCenters.isSeparated_of_subset_isNormalVariety ((FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN).var hW).1 hVW.1) P hR' hRV hsg.1 hc
    exact hsg.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ChartWithBallPoints
