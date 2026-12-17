import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LogLiftOfBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartEquationQuotientRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.KunzRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] {b : Bool} {Co Cs : StrictLogChart p n S}
variable {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]
  {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} {Rs : Subalgebra ks Ks}

def JacobianNormCondition (V : PerfectCompleteValuation p O) (sc : LogLiftChart ss Rs) (Del : sc.S') (μ : Fin n → ℕ) (s : sc.S') : Prop :=
  IsJacobianDeterminant V sc.L Del ∧ ∀ j', LiesOnChart V sc.C' j' → normAt V sc.C' j' sc.C'.monomial < normAt V sc.C' j' Del ^ 2 ∧
    (normAt V sc.C' j' s = 1 → normAt V sc.C' j' Del = normAt V sc.C' j' (∏ l, sc.C'.coord l ^ μ l))

theorem JacobianData.pre_one {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) : JacobianNormCondition V sc jd.Del jd.μ 1 :=
  ⟨jd.tieS, fun j' hj => let ⟨τ, h⟩ := id hj; let ⟨e1, e2⟩ := jd.normS j' τ h hj.isDistinguished_definingEquation; ⟨e2.trans_eq (congrArg (· ^ 2) e1.symm), fun _ => e1⟩⟩

theorem exists_logLift_tilt (ht : IsTiltRelated b Co Cs) (hc : cond b True ((p : ks) = 0)) (sc : LogLiftChart ss Rs) :
    ∃ Lo : LogLift p Co (sc.twistedChart Co), Lo.Φ = sc.L.Φ ∧ IsTiltRelated b (sc.twistedChart Co) sc.C' ∧ ∀ Del, IsJacobianDeterminant V sc.L Del → IsJacobianDeterminant V Lo Del := by
  have hF : sc.L.Φ (Co.definingEquation p) = 1 * (sc.twistedChart Co).definingEquation p := by
    rw [StrictLogChart.definingEquation, ht.monomial_eq, map_sub, map_mul, map_natCast, StrictLogChart.monomial, sc.L.hπ, one_mul, mul_assoc]; rfl
  cases b <;> obtain rfl : _ = _ := ht
  · refine ⟨⟨sc.L.Φ, sc.L.a, sc.L.a_zero, sc.L.u, sc.L.u_unit, sc.L.hx, 1, isUnit_one, hF, sc.L.wπ, sc.L.wπ_unit, sc.L.hπ⟩,
      rfl, ?_, fun _ h => h⟩
    have := sc.g0 hc rfl
    show sc.C' = { sc.C' with g := 0 }
    rw [← this]
  · refine ⟨⟨sc.L.Φ, sc.L.a, sc.L.a_zero, sc.L.u, sc.L.u_unit, sc.L.hx, 1, isUnit_one, hF, sc.L.wπ, sc.L.wπ_unit, sc.L.hπ⟩,
      rfl, ?_, fun _ h => h⟩
    show ({ sc.C' with g := sc.L.wπ * sc.L.Φ 0 } : StrictLogChart p n sc.S') = { sc.C' with g := 0 }
    rw [map_zero, mul_zero]

variable [FaithfulSMul ks Ks]

theorem nonempty_jacData_of_isCompletedLocalizationOf (hAC : MonicPolynomialsHaveRoots V) (P : MatchedPair V b so ss) (ps : ss.HasCenters V) {sc sc₁ : LogLiftChart ss Rs} {θ : sc.S' →+* sc₁.S'}
    (h : sc.IsCompletedLocalizationOf sc₁ θ) (hb : sc₁.IsLocalizedBlowupChart) {Del : sc.S'} {μ : Fin n → ℕ} {s : sc.S'} (hp : JacobianNormCondition V sc Del μ s)
    (hs : IsUnit (θ s)) : Nonempty (JacobianData V b sc₁ Co) := by
  obtain ⟨Lo, h1, h2, h3⟩ := exists_logLift_tilt (V := V) P.tilt (by have := P.chr; cases b; exacts [this.1, trivial]) sc₁
  have hS : ∀ j', LiesOnChart V sc₁.C' j' → normAt V sc₁.C' j' (θ Del) = normAt V sc₁.C' j' (∏ l, sc₁.C'.coord l ^ μ l) ∧
      normAt V sc₁.C' j' sc₁.C'.monomial < normAt V sc₁.C' j' (θ Del) ^ 2 := fun j' hj => by
    obtain ⟨τ, a⟩ := id hj
    obtain ⟨e1, e2⟩ := hp.2 (j'.comp θ) ⟨τ, h.isLift_comp a⟩
    simp only [h.normAt_comp] at e1 e2
    rw [h.prod_coord_pow_eq, h.monomial_eq]
    exact ⟨e2 (normAt_eq_one_of_isUnit hj hs), e1⟩
  refine ⟨⟨Lo, h1, h2, θ Del, μ, h3 _ (h.isJacobianDeterminant_map hp.1), h.isJacobianDeterminant_map hp.1, fun j' τ hj _ => ?_, fun j' τ hj _ => ?_, logLift_of_isLocalizedBlowupChart ps hb⟩⟩
  · obtain ⟨js, hq⟩ := exists_areCorrespondingPoints_right hAC h2 ⟨τ, hj⟩
    obtain ⟨e1, e2⟩ := hS js hq.2.1
    have e3 := e2.trans_le (pow_le_of_le_one zero_le (normAt_le_one hq.2.1 _) two_ne_zero)
    have e4 := hq.normAt_eq_of_normAt_monomial_lt h2 e3
    have e5 := hq.normAt_eq_of_normAt_monomial_lt h2 (e1 ▸ e3)
    exact ⟨e4.trans (e1.trans e5.symm), (hq.normAt_monomial_eq h2).trans_lt (e2.trans_eq (congrArg (· ^ 2) (e1.trans e5.symm)))⟩
  · obtain ⟨e1, e2⟩ := hS j' ⟨τ, hj⟩
    exact ⟨e1, e2.trans_eq (congrArg (· ^ 2) e1)⟩

theorem exists_jacobianNormCondition_of_isLocalizedBlowupChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
    {t₀ : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    (P : MatchedPair V b so ss) (ps : ss.HasCenters V) {sc : LogLiftChart ss Rs} (sp : PointsCorrespond V sc) (hb : sc.IsLocalizedBlowupChart) :
    ∃ (Del : sc.S') (μ : Fin n → ℕ) (s : sc.S'), s ∉ sc.z ∧ JacobianNormCondition V sc Del μ s := by
  classical
  obtain ⟨Del, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.jacobianDetIsIntrinsic V n S sc.S' Cs sc.C' sc.L
  have hJ : JacobianHypotheses V Cs sc.C' sc.L Del (ss.T.image ss.liftToChartRing) P.γ P.I sc.δ (ss.liftToChartRing sc.f₀) := by
    refine ⟨sc.hδ, Finset.mem_image_of_mem _ sc.hf₀, fun s hs => ?_, fun s' N => ?_, hD, fun j j'' τ τ'' hj hj'' _ _ hp => ?_,
      fun j' τ hj _ => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨c, hc, e⟩ := sc.gen f hf
      obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι ⟨c, hc⟩)
      refine ⟨c', Ideal.Quotient.eq.1 ?_⟩
      rw [map_mul, sc.mk_logLift_σ_eq_toQuotient (ss.hT _ hf), sc.mk_logLift_σ_eq_toQuotient (ss.hT _ sc.hf₀), hc', ← map_mul]
      exact congrArg _ (Subtype.ext e)
    · obtain ⟨m, u, a, a₁, y, h1, h2, h3, h4⟩ := exists_mul_pow_sub_mem_span_of_isLocalizedBlowupChart ps hb s' N
      exact ⟨m, u, a, a₁, y, h1, h2, h3, fun j τ hj _ => h4 j ⟨τ, hj⟩⟩
    · obtain ⟨w, hw⟩ := ps.sees j ⟨τ, hj⟩
      obtain ⟨w'', hw''⟩ := ps.sees j'' ⟨τ'', hj''⟩
      exact (iSup_valuation_eq_iSup_normAt hw'').symm.trans ((P.poly j j'' w w'' ⟨τ, hj⟩ ⟨τ'', hj''⟩ hp hw hw'').trans (iSup_valuation_eq_iSup_normAt hw))
    · rw [iSup_coe_eq_coe_finset_sup _ fun f => normAt V sc.C' j' (sc.L.Φ f), finset_sup_normAt_eq_normAt_prod_coord_pow ⟨τ, hj⟩]
  have hPF : PolydiscFactorsThroughUntiltRing V Cs sc.C' sc.L P.γ P.I := fun j' τ hj _ j'' τ'' hj'' _ hp => by
    obtain ⟨h1, R', hR', h2, -⟩ := sp.down j' ⟨τ, hj⟩
    obtain ⟨j₃, -, h3, h4⟩ := sp.up j'' R' ⟨τ'', hj''⟩ (P.openPolydiscChartTransfer _ j'' R' h1 ⟨τ'', hj''⟩ hp h2) hR'
    exact ⟨(Ideal.Quotient.mk _).comp j₃, fun s => Ideal.Quotient.eq.2 (h4 s)⟩
  have hbd := untiltNorm_monomial_pow_card_le_of_jacobianHypotheses V hAC Cs sc.C' sc.L Del _ P.γ P.I sc.δ _ hJ (polydiscFactorsThroughLift_of_polydiscFactorsThroughUntiltRing V hAC Cs sc.C' sc.L P.γ P.I hPF)
  have hpz : (p : sc.S') ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
  have hxz : sc.C'.monomial ∈ sc.z := sc.ccz (Ideal.subset_span (by simp))
  have hK := FlatnessAndRegularity.kunzRegularity.{u} p
  obtain ⟨-, hcomp, -⟩ := chartEquationQuotientIsRegularComplete hK n sc.S' sc.C' sc.C'.g sc.z hpz hxz
  obtain ⟨_, _⟩ := sp.kap sc.C'.g
  have := quotientPrime_isPrime sc.C' sc.z (definingEquation_mem_of_mem sc.C' sc.z hpz hxz)
  have hI := P.hI
  obtain ⟨-, -, μ, w, hw, e⟩ := isRegularLocalRing_and_eq_unit_mul_monomial V hAC hB hF1 hK Cs sc.C' sc.L Del P.γ P.r₀ P.I.card (by omega) P.hα sc.z hpz hxz
    (Ideal.span {Ideal.Quotient.mk _ sc.C'.monomial}) (Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk _ sc.C'.g, by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _⟩)
    hcomp ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hxz)) hbd
  obtain ⟨⟨a, c⟩, hac⟩ := IsLocalization.surj (quotientPrime sc.C' sc.z).primeCompl w
  have ha : a ∉ quotientPrime sc.C' sc.z := (IsLocalization.AtPrime.isUnit_to_map_iff _ _ a).1
    (hac ▸ hw.mul (IsLocalization.map_units _ c))
  obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists (quotientPrime sc.C' sc.z).primeCompl (Localization.AtPrime (quotientPrime sc.C' sc.z))
    (x := (c : ChartQuotient sc.C') * Ideal.Quotient.mk (Ideal.span {sc.C'.definingEquation p}) Del) (y := a * Ideal.Quotient.mk _ (∏ l, sc.C'.coord l ^ μ l))).1 (by
      rw [map_mul, map_mul, e, ← hac]; ring)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (c : ChartQuotient sc.C')
  obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (d : ChartQuotient sc.C')
  refine ⟨Del, μ, d' * c' * a, fun hz => ?_, hD, fun j' hj => ?_⟩
  · have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {sc.C'.definingEquation p})) hz
    rw [map_mul, map_mul, hc', hd'] at this
    exact (quotientPrime sc.C' sc.z).primeCompl.mul_mem (mul_mem d.2 c.2) ha this
  · obtain ⟨τ, h⟩ := id hj
    refine ⟨untiltNorm_monomial_lt_sq_of_pow_le V Cs sc.C' sc.L Del P.γ P.r₀ P.I.card P.hα hI j' τ h hj.isDistinguished_definingEquation (hbd j' τ h hj.isDistinguished_definingEquation), fun h1 => ?_⟩
    have h2 := normAt_eq_of_mk_eq hj (s := d' * (c' * Del)) (s' := d' * (a * ∏ l, sc.C'.coord l ^ μ l)) (by
      rw [map_mul, map_mul, map_mul, map_mul, hc', hd']; exact hd)
    simp only [normAt_mul hj] at h1 h2
    have one : ∀ {x y : ℝ≥0}, x ≤ 1 → y ≤ 1 → x * y = 1 → x = 1 ∧ y = 1 := fun hx hy h =>
      ⟨le_antisymm hx (h ▸ mul_le_of_le_one_right' hy), le_antisymm hy (h ▸ mul_le_of_le_one_left' hx)⟩
    obtain ⟨h3, h4⟩ := one (mul_le_one' (normAt_le_one hj _) (normAt_le_one hj _)) (normAt_le_one hj _) h1
    obtain ⟨h5, h6⟩ := one (normAt_le_one hj _) (normAt_le_one hj _) h3
    rwa [h4, h5, h6, one_mul, one_mul, one_mul, one_mul] at h2

theorem hasLocalIsoAtCenters_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
    {t₀ : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    (P : MatchedPair V b so ss) (ps : ss.HasCenters V) (hsp : ∀ Rs (sc : LogLiftChart ss Rs), PointsCorrespond V sc) (hex : HasChartAtSncPoints ss)
    (href : HasUnitAwayRefinement ss) (hρ : ExistsChartMapData V b so ss) (hloc : ChartMapsAreRegularLocalIso V b so ss) jo js Ro Rs (h : AreCorrespondingPoints V b Co Cs jo js)
    (ho : so.IsCenter V jo Ro) (hs : ss.IsCenter V js Rs) (hsnc : IsSncAt ss.boundaryIdeal Rs) : HasLocalIsoAtCenters V b so ss Ro Rs := by
  obtain ⟨R', h1, h2⟩ := ps.cen js h.2.1
  obtain rfl := ps.uniq js _ _ h.2.1 h1 hs
  obtain ⟨sc₀⟩ := hex _ hs.1 h2 hsnc
  obtain ⟨sc₁, b₁⟩ := exists_isLocalizedBlowupChart href sc₀
  obtain ⟨Del, μ, s, hz, hp⟩ := exists_jacobianNormCondition_of_isLocalizedBlowupChart hB hAC hF1 P ps (hsp _ sc₁) b₁
  obtain ⟨sc₂, θ₂, u₂, r₂, f₂, a₂⟩ := href _ sc₁ s hz
  have b₂ := b₁.of_isCompletedLocalizationOf r₂ f₂ a₂
  obtain ⟨jd₂⟩ := nonempty_jacData_of_isCompletedLocalizationOf hAC P ps r₂ b₂ hp u₂
  obtain ⟨s', hz', H⟩ := hρ jo js Ro _ h ho hs sc₂ jd₂
  obtain ⟨sc₃, θ₃, u₃, r₃, f₃, a₃⟩ := href _ sc₂ s' hz'
  obtain ⟨jd₃⟩ := nonempty_jacData_of_isCompletedLocalizationOf hAC P ps r₃ (b₂.of_isCompletedLocalizationOf r₃ f₃ a₃) jd₂.pre_one (by rw [map_one]; exact isUnit_one)
  obtain ⟨rd, hrd⟩ := H sc₃ θ₃ u₃ r₃ jd₃
  exact ⟨sc₃, jd₃, rd, hrd, hloc _ _ sc₃ jd₃ rd hrd⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
