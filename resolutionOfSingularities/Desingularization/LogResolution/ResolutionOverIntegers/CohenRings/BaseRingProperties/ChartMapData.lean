import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartMapProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.NormalizedBlowupChartExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CharP κ p] [CommRing ko]
  [Field Ko] [Algebra ko Ko] [FaithfulSMul ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] [FaithfulSMul ks Ks] {b : Bool}
  {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} {Ro : Subalgebra ko Ko} {Rs : Subalgebra ks Ks}
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {red : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ} {t₀ : Fin m → Λ} {φ : Λ →+* Λ}

theorem normAt_prod_pow {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) (δ : Fin n → ℕ) :
    normAt V C j (∏ l, C.coord l ^ δ l) = ∏ l, normAt V C j (C.coord l) ^ δ l := by
  rw [normAt, map_prod, untiltNorm_prod V hj.isDistinguished_definingEquation_wittVector]; simp only [map_pow, untiltNorm_pow V hj.isDistinguished_definingEquation_wittVector]

theorem normAt_generators_max_eq_normAt_coord_pow (hAC : MonicPolynomialsHaveRoots V) (P : MatchedPair V b so ss) {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co)
    (σ : so.T → S) (hσ : ∀ f : so.T, Ideal.Quotient.mk _ (σ f) = so.fch.ι ⟨f, so.hT f f.2⟩)
    {j : sc.S' →+* WittVector p O} (hj : LiesOnChart V (sc.twistedChart Co) j) :
    (∀ f, normAt V (sc.twistedChart Co) j (sc.L.Φ (σ f)) ≤ normAt V (sc.twistedChart Co) j (∏ l, sc.C'.coord l ^ sc.δ l)) ∧
      (∃ f, normAt V (sc.twistedChart Co) j (sc.L.Φ (σ f)) = normAt V (sc.twistedChart Co) j (∏ l, sc.C'.coord l ^ sc.δ l)) ∧
      normAt V (sc.twistedChart Co) j (∏ l, sc.C'.coord l ^ sc.δ l) ≠ 0 := by
  obtain ⟨j', h⟩ := exists_areCorrespondingPoints_right hAC jd.tilt' hj
  have hc := AreCorrespondingPoints.comp_logLift jd.Lo sc.L jd.sameΦ h
  obtain ⟨wo, hwo⟩ := (doubleChartSide_hasCenters V so).sees _ hc.1
  obtain ⟨R', hR', ⟨-, ws, hws, hcen⟩, hv⟩ := sc.exists_isCenter_mem_spec_affineRing V h.2.1
  have hA := (ss.b0.base.spec_iff.1 hR').2.1
  have e1 : normAt V (sc.twistedChart Co) j (∏ l, sc.C'.coord l ^ sc.δ l) = normAt V sc.C' j' (∏ l, sc.C'.coord l ^ sc.δ l) := by
    rw [normAt_prod_pow h.2.1]
    refine (normAt_prod_pow hj sc.δ).trans (Finset.prod_congr rfl fun l _ => ?_)
    by_cases hl : l ∈ sc.C'.xs
    · exact congrArg (· ^ sc.δ l) (AreCorrespondingPoints.normAt_coord_eq_of_mem_logCoords jd.tilt' h hl)
    · rw [sc.hδ l hl, pow_zero, pow_zero]
  obtain ⟨w, hw, hf₀⟩ := sc.mono
  have e2 : ws.v sc.f₀ = normAt V sc.C' j' (∏ l, sc.C'.coord l ^ sc.δ l) := by
    have hu : IsUnitIn R' (w : Ks) := let h := (ss.b0.base.isU_iff w).2 hw; ⟨hA h.1, h.2.1, hA h.2.2⟩
    have h1 : ws.v w = 1 := le_antisymm (hcen.2 _ hu.1).1 (not_lt.1 fun h => (hcen.2 _ hu.1).2.1 h hu)
    rw [hf₀, MulMemClass.coe_mul, ws.mul _ (hcen.1 (hA (Subtype.mem _))) _ (hcen.1 hu.1), h1, mul_one]
    exact hv ws hws _ _ (by simp only [map_prod, map_pow, sc.hx])
  obtain ⟨fs, hfs, e3, m3⟩ := exists_mem_iSup_eq_and_le ss.T ⟨_, sc.hf₀⟩ ws.v ws.nonneg
  obtain ⟨fo, hfo, e4, m4⟩ := exists_mem_iSup_eq_and_le so.T (let ⟨f, h, _⟩ := so.hT0; ⟨f, h⟩) wo.v wo.nonneg
  have e5 : ws.v fs = ws.v sc.f₀ := le_antisymm (by
    obtain ⟨c, hc, rfl⟩ := sc.gen fs hfs
    rw [ws.mul _ (hws.1 (ss.hT _ sc.hf₀)) _ (hcen.1 (hA hc))]
    exact mul_le_of_le_one_right (ws.nonneg _) (hcen.2 _ (hA hc)).1) (m3 _ sc.hf₀)
  have e6 : wo.v fo = normAt V (sc.twistedChart Co) j (∏ l, sc.C'.coord l ^ sc.δ l) := by
    rw [← e4, P.h1 _ _ wo ws hc hwo hws, e3, e5, e2, e1]
  have e7 : ∀ f : so.T, wo.v f = normAt V (sc.twistedChart Co) j (sc.L.Φ (σ f)) := fun f => by
    rw [hwo.2 ⟨f, so.hT f f.2⟩ _ (hσ f), ← jd.sameΦ, normAt_comp_logLift jd.Lo]
  refine ⟨fun f => ?_, ⟨⟨fo, hfo⟩, ?_⟩, ?_⟩
  · exact_mod_cast (e7 f).symm.le.trans ((m4 f f.2).trans e6.le)
  · exact_mod_cast (e7 ⟨fo, hfo⟩).symm.trans e6
  · refine (normAt_prod_pow hj sc.δ).trans_ne (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
    by_cases hl : l ∈ sc.C'.xs
    · refine pow_ne_zero _ fun h0 => hj.normAt_monomial_ne_zero_wittVector ((normAt_prod_pow hj _).trans (Finset.prod_eq_zero (Finset.mem_univ l) ?_))
      rw [h0, zero_pow (by have := sc.C'.α_pos l hl; exact Nat.one_le_iff_ne_zero.1 this)]
    · rw [sc.hδ l hl, pow_zero]; exact one_ne_zero

theorem existsChartMapData (hB : FrobeniusLiftBase Λ p κ red s₀ t₀ φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (P : MatchedPair V b so ss) :
    ExistsChartMapData V b so ss := by
  intro jo js Ro Rs hP ho hs sc jd
  have hpz := sc.ccz (natCast_mem_completionIdeal _)
  have hxz : (sc.twistedChart Co).monomial ∈ sc.z := sc.ccz (monomial_mem_completionIdeal _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := chartEquationQuotientIsRegularComplete.{u} (p := p) (FlatnessAndRegularity.kunzRegularity p) n sc.S' (sc.twistedChart Co) (sc.twistedChart Co).g sc.z hpz hxz
  obtain ⟨_, _⟩ := exists_finiteType_chartQuotient_monomial hAC sc Co
  have : IsNoetherianRing (ChartQuotient (sc.twistedChart Co)) := h1
  have : (quotientPrime (sc.twistedChart Co) sc.z).IsPrime := h3
  have : IsRegularLocalRing (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) := h4
  have hFF := definingEquation_mem_of_mem (sc.twistedChart Co) sc.z hpz hxz
  have hx0 := monomial_ne_zero_of_isPartOfRegularSystemOfParameters _ sc.z hpz hxz h5
  have : IsDomain (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z)) := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hVAL := memSpanOfNormLeAtPoints_of_completeSeminormIsUntiltNorm V Λ κ hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.completeSeminormIsUntiltNorm V Λ κ red s₀ t₀ φ) hAC hF1 (ChartQuotient (sc.twistedChart Co)) _
    (natCast_mem_span_monomial _) h2 (quotientPrime (sc.twistedChart Co) sc.z) ((Ideal.span_singleton_le_iff_mem _).2 ((mk_mem_quotientPrime_iff hFF _).2 hxz)) inferInstance
    inferInstance
  let q : sc.S' →+* ChartQuotient (sc.twistedChart Co) := Ideal.Quotient.mk _
  let ι := algebraMap (ChartQuotient (sc.twistedChart Co)) (Localization.AtPrime (quotientPrime (sc.twistedChart Co) sc.z))
  let χ : ChartQuotient Co →+* ChartQuotient (sc.twistedChart Co) := Ideal.quotientMap _ sc.L.Φ ((Ideal.span_singleton_le_iff_mem _).2 (by
    rw [Ideal.mem_comap, ← jd.sameΦ, jd.Lo.map_equation_eq_unit_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  let ψ : so.R →+* ChartQuotient (sc.twistedChart Co) := χ.comp so.fch.ι
  have hψ : ∀ a s, Ideal.Quotient.mk _ s = so.fch.ι a → ψ a = q (sc.L.Φ s) := fun a s h => congrArg χ h.symm
  choose σ hσ using fun f : so.T => Ideal.Quotient.mk_surjective (so.fch.ι ⟨f, so.hT f f.2⟩)
  obtain ⟨j, hj, hv⟩ := exists_liesOnChart_of_completionIdeal_le hB hAC hF1 sc Co sc.z sc.ccz
  obtain ⟨-, ⟨f₁, e₁⟩, hne⟩ := normAt_generators_max_eq_normAt_coord_pow hAC P jd σ hσ hj
  obtain ⟨-, hmul, -, -, -, hle1, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation_wittVector
  have one : ∀ s ∉ sc.z, normAt V (sc.twistedChart Co) j s = 1 := fun s h => le_antisymm (hle1 _) (not_lt.1 fun h' => h ((hv s).2 h'))
  have eqn : ∀ x y : sc.S', ι (q x) = ι (q y) → normAt V (sc.twistedChart Co) j x = normAt V (sc.twistedChart Co) j y := fun x y h => by
    obtain ⟨⟨c, hc⟩, h⟩ := (IsLocalization.eq_iff_exists (quotientPrime (sc.twistedChart Co) sc.z).primeCompl _).1 h
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h' : c * x - c * y ∈ Ideal.span {(sc.twistedChart Co).definingEquation p} := Ideal.Quotient.eq.1 h
    have := hcong (j (c * x)) (j (c * y)) (by rw [← map_sub]; exact map_mem_span_singleton _ h')
    have e := one c fun h => hc ((mk_mem_quotientPrime_iff hFF c).2 h)
    rwa [map_mul, map_mul, hmul, hmul, show untiltNorm V _ (j c) = 1 from e, one_mul, one_mul] at this
  have hg : ι (q (∏ l, sc.C'.coord l ^ sc.δ l)) ≠ 0 := fun h => hne ((eqn _ 0 (by rw [h, map_zero, map_zero])).trans (by
    rw [normAt, map_zero]; exact untiltNorm_eq_zero_of_mem_span V hj.isDistinguished_definingEquation_wittVector (zero_mem _)))
  have dv : ∀ f, ι (q (∏ l, sc.C'.coord l ^ sc.δ l)) ∣ ι (q (sc.L.Φ (σ f))) := fun f => by
    have := hVAL (q (sc.twistedChart Co).monomial * q (sc.L.Φ (σ f))) (q (sc.twistedChart Co).monomial * q (∏ l, sc.C'.coord l ^ sc.δ l))
      (by rw [map_mul]; exact mul_ne_zero hx0 hg) fun ξ η hξ hc => by
        rw [map_mul, map_mul, untiltRingNorm_mul V hξ, untiltRingNorm_mul V hξ]
        by_cases h0 : η (q (sc.twistedChart Co).monomial) = 0
        · rw [h0, (untiltRingNorm_eq_zero_iff V hξ 0).2 rfl, zero_mul, zero_mul]
        · obtain ⟨j', hj', hv'⟩ := exists_liesOnChart_normAt_eq_untiltRingNorm hAC hξ η h0 ((hc _).1 ((mk_mem_quotientPrime_iff hFF _).2 hxz))
          rw [← hv', ← hv', ← hv']
          exact mul_le_mul_right ((normAt_generators_max_eq_normAt_coord_pow hAC P jd σ hσ hj').1 f) _
    rw [Ideal.mem_span_singleton, map_mul, map_mul] at this
    exact (mul_dvd_mul_iff_left hx0).1 this
  obtain ⟨c, hc⟩ := dv f₁
  have hcu : IsUnit c := by
    obtain ⟨⟨u, ⟨v, hv'⟩⟩, e⟩ := IsLocalization.surj (quotientPrime (sc.twistedChart Co) sc.z).primeCompl c
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 := eqn (sc.L.Φ (σ f₁) * v) ((∏ l, sc.C'.coord l ^ sc.δ l) * u) (by
      rw [map_mul, map_mul, map_mul, map_mul, hc, mul_assoc]; exact congrArg _ e)
    have e' := one v fun h => hv' ((mk_mem_quotientPrime_iff hFF v).2 h)
    rw [normAt, normAt, map_mul, map_mul, hmul, hmul, show untiltNorm V _ (j v) = 1 from e', mul_one] at h1
    have h2 : normAt V (sc.twistedChart Co) j u = 1 := mul_left_cancel₀ hne (h1.symm.trans (e₁.trans (mul_one _).symm))
    have h3 : q u ∉ quotientPrime (sc.twistedChart Co) sc.z := fun h => ((hv u).1 ((mk_mem_quotientPrime_iff hFF u).1 h)).ne h2
    exact isUnit_of_mul_isUnit_left (e ▸ IsLocalization.map_units _ (⟨q u, h3⟩ : (quotientPrime (sc.twistedChart Co) sc.z).primeCompl))
  have e0 : ∀ f : so.T, (ι.comp ψ) ⟨f, so.hT f f.2⟩ = ι (q (sc.L.Φ (σ f))) := fun f => congrArg ι (hψ _ _ (hσ f))
  have h0 : (ι.comp ψ) ⟨f₁, so.hT _ f₁.2⟩ ≠ 0 := by rw [e0, hc]; exact mul_ne_zero hg hcu.ne_zero
  obtain ⟨ρz, hρz⟩ := exists_ringHom_normalizedBlowupChart_extend so.b0.base so.chart (T := so.T) so.hT f₁.2 (ι.comp ψ) h0 fun f h => by
    rw [e0, e0 ⟨f, h⟩, hc]; exact (hcu.mul_right_dvd).2 (dv _)
  have hch := (so.b0.normalizedBlowupProperties.blc_chart (s := (f₁ : Ko)) so.chart so.T.finite_toSet).1
  obtain ⟨s, hs', H⟩ := exists_ringHom_extend_of_isUnit (le_normalizedBlowupChart _ _ _) hch.1 _ ψ ρz hρz
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨s, fun h => hs' ((mk_mem_quotientPrime_iff hFF s).2 h), fun sc₁ θ hθ hr jd₁ => ?_⟩
  obtain ⟨r1, r2, -, r4, -, r6, -⟩ := hr
  have eF : θ ((sc.twistedChart Co).definingEquation p) = (sc₁.twistedChart Co).definingEquation p := by
    show θ ((p : sc.S') - (∏ i, sc.C'.τ (MvPolynomial.X i) ^ sc.C'.α i) * (sc.L.wπ * sc.L.Φ Co.g)) =
      (p : sc₁.S') - (∏ i, sc₁.C'.τ (MvPolynomial.X i) ^ sc₁.C'.α i) * (sc₁.L.wπ * sc₁.L.Φ Co.g)
    simp only [r1, r2, r4, r6, map_sub, map_mul, map_prod, map_pow, map_natCast, RingHom.comp_apply]
  let θ' : ChartQuotient (sc.twistedChart Co) →+* ChartQuotient (sc₁.twistedChart Co) := Ideal.quotientMap _ θ ((Ideal.span_singleton_le_iff_mem _).2 (by
    rw [Ideal.mem_comap, eF]; exact Ideal.mem_span_singleton_self _))
  obtain ⟨ρ, hρ⟩ := H _ θ' (hθ.map (Ideal.Quotient.mk _))
  let rd : ChartMapData so Ro sc₁ := ⟨_, hch, so.spec_normalizedBlowupChart_subset_blowupModel f₁.2 fun h => h0 (by
    rw [show (⟨f₁, so.hT _ f₁.2⟩ : so.R) = 0 from Subtype.ext h, map_zero]), le_normalizedBlowupChart _ _ _, ρ, fun a s hs => by
      rw [hρ, hψ a s hs, r1]; rfl⟩
  exact ⟨rd, chartMapProperties hB hAC hF1 P hP ho hs jd₁ rd⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
