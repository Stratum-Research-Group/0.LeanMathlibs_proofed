import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.NewtonLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal IsLocalRing
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

namespace UnitBall
section
variable {n : ℕ} {S' : Type u} [CommRing S'] {C : StrictLogChart p n S'} {ξ₁ ξ₂ ξ₃ : WittVector p O}
  {j₁ j₂ j₃ : S' →+* WittVector p O}

theorem InUnitBall.symm (h : InUnitBall V C ξ₁ j₁ ξ₂ j₂) : InUnitBall V C ξ₂ j₂ ξ₁ j₁ :=
  ⟨let ⟨r, hr, h⟩ := h.1; ⟨r, hr, fun s => by rw [Valuation.map_sub_swap]; exact h s⟩,
    fun l hl => (h.2 l hl).symm⟩

theorem InUnitBall.trans (h₂ : IsDistinguished V ξ₂) (h₃ : IsDistinguished V ξ₃) (h : InUnitBall V C ξ₁ j₁ ξ₂ j₂) (h' : InUnitBall V C ξ₂ j₂ ξ₃ j₃) :
    InUnitBall V C ξ₁ j₁ ξ₃ j₃ := by
  obtain ⟨⟨r, hr, a⟩, b⟩ := h
  obtain ⟨⟨r', hr', a'⟩, b'⟩ := h'
  refine ⟨⟨max r r', max_lt hr hr', fun s => ?_⟩, fun l hl => (b l hl).trans h₂ h₃ (b' l hl)⟩
  rw [← sub_add_sub_cancel _ (WittVector.constantCoeff (j₂ s))]
  exact (V.v.map_add _ _).trans (max_le_max (a s) (a' s))

theorem InUnitBall.of_span_eq {ξ₁' ξ₂' : WittVector p O} (h : InUnitBall V C ξ₁ j₁ ξ₂ j₂) (e₁ : Ideal.span {ξ₁'} = Ideal.span {ξ₁})
    (e₂ : Ideal.span {ξ₂'} = Ideal.span {ξ₂}) : InUnitBall V C ξ₁' j₁ ξ₂' j₂ :=
  ⟨h.1, fun l hl => (h.2 l hl).of_span_eq e₁ e₂⟩

theorem inUnitBall_of_corresponds {jt : S' →+* WittVector p O} (hj : LiesOnChart V C j₁)
    (h : Corresponds V C j₁ ((WittVector.constantCoeff : WittVector p O →+* O).comp jt)) :
    InUnitBall V C (j₁ (C.definingEquation p)) j₁ (p : WittVector p O) jt := by
  refine ⟨⟨max (V.v (WittVector.constantCoeff (j₁ (C.definingEquation p))))
      (V.v (boundaryMonomialAt C ((WittVector.constantCoeff : WittVector p O →+* O).comp jt))),
      max_lt (v_constantCoeff_lt_one_of_isDistinguished V hj.isDistinguished_definingEquation) h.1.2, fun s => ?_⟩, fun l hl => ?_⟩
  · have := (untiltNorm_le_iff_of_valuation_le hj.isDistinguished_definingEquation (le_max_left _ _) _).1
      ((((ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.1 _ _).2 (h.2.2 s)).trans (le_max_right _ _))
    rwa [map_sub, reduction_teichmuller] at this
  · have h0 : WittVector.constantCoeff (jt (C.coord l)) ≠ 0 := fun h0 =>
      h.1.1 (Finset.prod_eq_zero (Finset.mem_univ l) (by
        rw [RingHom.comp_apply, h0, zero_pow (by have := C.α_pos l hl; omega)]))
    have hp : 0 < V.v (WittVector.constantCoeff (jt (C.coord l))) :=
      pos_iff_ne_zero.2 fun h => h0 (V.eq_zero _ h)
    refine ⟨_, h0, (h.2.1 l hl).trans_lt (mul_lt_of_lt_one_left hp h.1.2), ?_⟩
    rw [untiltNorm_p, map_sub, reduction_teichmuller, sub_self, map_zero]; exact hp

theorem inUnitBall_of_areCorrespondingPoints {b : Bool} {Co Cs : StrictLogChart p n S'} (ht : IsTiltRelated b Co Cs) (h : AreCorrespondingPoints V b Co Cs j₁ j₂) :
    InUnitBall V Cs (j₁ (Co.definingEquation p)) j₁ (j₂ (Cs.definingEquation p)) j₂ := by
  cases b <;> obtain rfl : _ = _ := ht
  · rw [tiltChart_definingEquation, map_natCast]; exact inUnitBall_of_corresponds h.1 h.2.2
  · rw [tiltChart_definingEquation, map_natCast]; exact (inUnitBall_of_corresponds h.2.1 h.2.2).symm

theorem inUnitBall_of_isNear (h₁ : LiesOnChart V C j₁) (h₂ : LiesOnChart V C j₂) (hn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j₁ j₂) (hd : chartDistance V C j₁ j₂ < 1) :
    InUnitBall V C (j₁ (C.definingEquation p)) j₁ (j₂ (C.definingEquation p)) j₂ := by
  obtain ⟨ϖ, hϖ, hn⟩ := hn
  refine ⟨⟨max (V.v (WittVector.constantCoeff (j₂ (C.definingEquation p)))) (V.v ϖ), max_lt (v_constantCoeff_lt_one_of_isDistinguished V h₂.isDistinguished_definingEquation) hϖ,
    fun s => ?_⟩, fun l hl => ?_⟩
  · rw [Valuation.map_sub_swap, ← map_sub]
    refine (untiltNorm_le_iff_of_valuation_le h₂.isDistinguished_definingEquation (le_max_left _ _) _).1
      ((((ChartDistanceProperties.untiltNormIsValuation V _ h₂.isDistinguished_definingEquation).2.2.2.1 _ _).2 ?_).trans (le_max_right _ _))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hn s)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [RingHom.comp_apply, ← map_sub, ← map_mul, Ideal.Quotient.eq] at hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hy
    exact Ideal.mem_span_pair.2 ⟨y, -z, by linear_combination -hz⟩
  · obtain ⟨τ, hτ⟩ := id h₁
    obtain ⟨w, hw, e⟩ := hτ.1 l hl
    have hw1 : V.v (WittVector.constantCoeff w) = 1 := le_antisymm (V.le_one _) (by
      obtain ⟨y, hy⟩ := (hw.map WittVector.constantCoeff).exists_right_inv
      calc 1 = V.v (WittVector.constantCoeff w) * V.v y := by rw [← map_mul, hy, map_one]
        _ ≤ _ := mul_le_of_le_one_right' (V.le_one _))
    have hp : 0 < V.v (τ l) := pos_iff_ne_zero.2 fun h => ne_zero_of_isLift_of_mem_logCoords V hτ hl (V.eq_zero _ h)
    have ev : V.v (τ l * WittVector.constantCoeff w) = V.v (τ l) := by rw [map_mul, hw1, mul_one]
    have key : ∀ {ξ : WittVector p O}, IsDistinguished V ξ →
        untiltNorm V ξ (j₁ (C.coord l) - WittVector.teichmuller p (τ l * WittVector.constantCoeff w)) < V.v (τ l) :=
      fun {ξ} hξ => by
        rw [e, map_mul, ← mul_sub, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
        exact mul_lt_of_lt_one_right hp ((untiltNorm_sub_teichmuller_le hξ w).trans_lt (v_constantCoeff_lt_one_of_isDistinguished V hξ))
    refine ⟨τ l * WittVector.constantCoeff w, fun h0 => hp.ne' (by rw [← ev, h0, map_zero]),
      ev ▸ key h₁.isDistinguished_definingEquation, ?_⟩
    have h3 := (Finset.le_sup (f := fun i => untiltNorm V (j₂ (C.definingEquation p)) (j₂ (C.coord i) - j₁ (C.coord i)) /
      untiltNorm V (j₂ (C.definingEquation p)) (j₁ (C.logFactor i))) (Finset.mem_univ l)).trans_lt hd
    simp only [StrictLogChart.logFactor, if_pos hl, untiltNorm_coord_of_isLift V hτ h₂.isDistinguished_definingEquation hl] at h3
    have := (ChartDistanceProperties.untiltNormIsValuation V _ h₂.isDistinguished_definingEquation).2.2.1 (j₂ (C.coord l) - j₁ (C.coord l))
      (j₁ (C.coord l) - WittVector.teichmuller p (τ l * WittVector.constantCoeff w))
    rw [sub_add_sub_cancel] at this
    rw [ev]
    exact this.trans_lt (max_lt ((div_lt_one hp).1 h3) (key h₂.isDistinguished_definingEquation))

end

theorem exists_isExtension_comp_of_liesOver_logLiftChart {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k] [Field K]
    [Algebra k K] {sd : DoubleChartSide p C κ k K} {Rs : Subalgebra k K} {sc : LogLiftChart sd Rs} (ps : sd.HasCenters V) (h : sc.A' ≤ Rs)
    (ρs : Rs →+* Localization.AtPrime (quotientPrime sc.C' sc.z))
    (hρ : ∀ a : sc.A', ρs (Subalgebra.inclusion h a) = algebraMap _ _ (sc.familyProperties.ι a)) {j : S →+* WittVector p O}
    {j' : sc.S' →+* WittVector p O}
    (hj : LiesOnChart V C j) (hj' : LiesOnChart V sc.C' j') (hc : sd.IsCenter V j Rs) (ho : LiesOver C sc.C' sc.L.Φ j' j) :
    ∃ η : Localization.AtPrime (quotientPrime sc.C' sc.z) →+* UntiltRing V (j (C.definingEquation p)),
      (∀ s, η (algebraMap (ChartQuotient sc.C') _ (Ideal.Quotient.mk _ s)) = Ideal.Quotient.mk _ (j' s)) ∧
        sd.IsExtension V j (η.comp ρs) := by
  have he : sd.IsExtension V j ((evalOfSpanEq sc.C' j' ho.1).comp sc.familyProperties.ι) := fun a h s hs => by
    rw [RingHom.comp_apply, show (⟨a, h⟩ : sc.A') = Subalgebra.inclusion sc.le a from rfl, ← sc.compat a s hs]
    exact Ideal.Quotient.eq.2 (ho.2 s)
  obtain ⟨R', -, h2, h3, -⟩ := ps.ofExt j sc.A' _ hj sc.chart sc.sub sc.le he
  have eR := ps.uniq j _ _ hj h2 hc
  obtain ⟨w, hw, hwc⟩ := hc.2
  have hF := definingEquation_mem_of_mem _ _ (natCast_mem_centerIdeal sc) (monomial_mem_centerIdeal sc)
  obtain ⟨η, hη⟩ := exists_ringHom_localization_comp_eq_evalOfSpanEq sc.C' (quotientPrime sc.C' sc.z) hj.isDistinguished_definingEquation j' ho.1 fun s hs => by
    obtain ⟨a, y, e⟩ := (sc.familyProperties.modπ 1).1 s
    obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι a)
    rw [sub_eq_iff_eq_add, pow_one] at e
    have hx : Ideal.Quotient.mk _ (sc.C'.monomial * y) ∈ (untiltMaximalIdeal hj.isDistinguished_definingEquation).comap (evalOfSpanEq sc.C' j' ho.1) := by
      rw [map_mul]
      exact Ideal.mul_mem_right _ _
        (((untiltRingNorm_mk V hj.isDistinguished_definingEquation _).trans (untiltNorm_congr V ho.1.symm _)).trans_lt hj'.normAt_monomial_lt_one)
    have h4 : sc.familyProperties.ι a ∈ (untiltMaximalIdeal hj.isDistinguished_definingEquation).comap (evalOfSpanEq sc.C' j' ho.1) :=
      (Ideal.add_mem_iff_right _ hx).1 (e ▸ (untiltRingNorm_mk V hj.isDistinguished_definingEquation _).trans_lt hs)
    rw [e, ← hs₀]
    refine add_mem ((mk_mem_quotientPrime_iff _ hF _).2 (Ideal.mul_mem_right _ _ (monomial_mem_centerIdeal sc)))
      ((mk_mem_quotientPrime_iff _ hF _).2 ((sc.hz a s₀ hs₀).2 ?_))
    rw [← (hwc.2 a (h a.2)).2, h3 w hw a]
    exact_mod_cast h4
  refine ⟨η, fun s => hη _, fun a h' s hs => ?_⟩
  rw [RingHom.comp_apply, show (⟨a, h'⟩ : Rs) = Subalgebra.inclusion h (Subalgebra.inclusion sc.le a) from rfl,
    hρ, hη]
  exact he a (sc.le a.2) s hs

end UnitBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.UnitBall

theorem unitBallsCorrespond_of_existsLocalIsoAtCenters (hAC : MonicPolynomialsHaveRoots V) {b : Bool} {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S}
    {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko] [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]
    [FaithfulSMul ks Ks] {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} (P : MatchedPair V b so ss) (po : so.HasCenters V)
    (ps : ss.HasCenters V)
    (hsp : ∀ Rs (sc : LogLiftChart ss Rs), PointsCorrespond V sc)
    (hbr : ∀ jo js Ro Rs, AreCorrespondingPoints V b Co Cs jo js → so.IsCenter V jo Ro → ss.IsCenter V js Rs → IsSncAt ss.boundaryIdeal Rs →
      HasLocalIsoAtCenters V b so ss Ro Rs) :
    UnitBallsCorrespond V b so ss := by
  intro jo js Ro Rs h co cs hs jo₂ js₂ h₂
  obtain ⟨Ro₂, co₂, -⟩ := po.cen jo₂ h₂.1
  obtain ⟨Rs₂, cs₂, -⟩ := ps.cen js₂ h₂.2.1
  have t₁ := P.tubes _ _ _ _ _ _ _ _ h h₂ co cs co₂ cs₂
  have t₂ := P.tubes _ _ _ _ _ _ _ _ h₂ h co₂ cs₂ co cs
  suffices key : Ro₂ = Ro → Rs₂ = Rs → (ss.InUnitBall V Rs js js₂ ↔ so.InUnitBall V Ro jo jo₂) from
    ⟨fun hb => by
      have e := ps.uniq _ _ _ h₂.2.1 cs₂ hb.2.1
      exact (key (le_antisymm (t₁.2 e.le) (t₂.2 e.ge)) e).1 hb, fun hb => by
      have e := po.uniq _ _ _ h₂.1 co₂ hb.2.1
      exact (key e (le_antisymm (t₁.1 e.le) (t₂.1 e.ge))).2 hb⟩
  rintro rfl rfl
  obtain ⟨sc, jd, rd, hf, _, _, _, ρz, s, ι, x0, hρ, -, hm, hres, hι, hι', hx0, hx, hπ⟩ := hbr jo js _ _ h co cs hs
  obtain ⟨js', a₁, b₁⟩ := (hsp _ sc).up js _ h.2.1 cs sc.mem
  obtain ⟨js₂', a₂, b₂⟩ := (hsp _ sc).up js₂ _ h₂.2.1 cs₂ sc.mem
  obtain ⟨jo', jp, c₁, d₁, e₁, f₁, g₁⟩ := hasNearbyCorrespondingLift_of_jacobianData hAC P.tilt jd jo js js' h a₁ b₁
  obtain ⟨jo₂', jp₂, c₂, d₂, e₂, f₂, g₂⟩ := hasNearbyCorrespondingLift_of_jacobianData hAC P.tilt jd jo₂ js₂ js₂' h₂ a₂ b₂
  obtain ⟨hle, _, ρs, hρs, hms, hress, hxs, hπs⟩ := exists_localRingHom_and_regular_coords sc ps hs hι hι'
  have hα : ∀ i, 1 ≤ sc.C'.α (ι i) := fun i => sc.C'.α_pos _ ((hι' _).2 ⟨i, rfl⟩)
  obtain ⟨η₁, u₁, v₁⟩ := exists_isExtension_comp_chartMap_of_liesOver po hf ρz hρ h.1 co d₁
  obtain ⟨η₂, u₂, v₂⟩ := exists_isExtension_comp_chartMap_of_liesOver po hf ρz hρ h₂.1 co₂ d₂
  obtain ⟨θ₁, u₃, v₃⟩ := exists_isExtension_comp_of_liesOver_logLiftChart ps hle ρs hρs h.2.1 a₁ cs b₁
  obtain ⟨θ₂, u₄, v₄⟩ := exists_isExtension_comp_of_liesOver_logLiftChart ps hle ρs hρs h₂.2.1 a₂ cs₂ b₂
  have nu : ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} [IsLocalRing R] {y : R},
      y ∈ maximalIdeal R → ¬ IsUnitIn R (y : K) := fun {k K _ _ _ R _ y} hy hu =>
    hy (IsUnit.of_mul_eq_one ⟨_, hu.2.2⟩ (Subtype.ext (mul_inv_cancel₀ hu.2.1)))
  have Bo := (side_inUnitBall_iff_isNear_and_monomial_equiv po h.1 h₂.1 co co₂ v₁ v₂).trans (isNear_comp_and_monomial_equiv_iff_inUnitBall (sc.twistedChart Co) _ ρz hm hres ι x0 hι' hx _
    (exists_monomial_mul_unit_of_mem_boundaryMonoid hx0 hα hπ).1 (exists_monomial_mul_unit_of_mem_boundaryMonoid hx0 hα hπ).2 h.1.isDistinguished_definingEquation h₂.1.isDistinguished_definingEquation η₁ η₂ u₁ u₂
    (fun y hy => (untiltRingNorm_lt_one_iff_not_isUnitIn po h.1 co v₁ y).2 (nu hy)) fun y hy => (untiltRingNorm_lt_one_iff_not_isUnitIn po h₂.1 co₂ v₂ y).2 (nu hy))
  have Bs := (side_inUnitBall_iff_isNear_and_monomial_equiv ps h.2.1 h₂.2.1 cs cs₂ v₃ v₄).trans (isNear_comp_and_monomial_equiv_iff_inUnitBall sc.C' _ ρs hms hress ι _ hι'
    (fun i => ⟨1, isUnit_one, by rw [hρs, sc.hx, mul_one]⟩) _
    (exists_monomial_mul_unit_of_mem_boundaryMonoid hxs hα hπs).1 (exists_monomial_mul_unit_of_mem_boundaryMonoid hxs hα hπs).2 h.2.1.isDistinguished_definingEquation h₂.2.1.isDistinguished_definingEquation θ₁ θ₂ u₃ u₄
    (fun y hy => (untiltRingNorm_lt_one_iff_not_isUnitIn ps h.2.1 cs v₃ y).2 (nu hy)) fun y hy => (untiltRingNorm_lt_one_iff_not_isUnitIn ps h₂.2.1 cs₂ v₄ y).2 (nu hy))
  have r₁ : InUnitBall V sc.C' (jo (Co.definingEquation p)) jo' (js (Cs.definingEquation p)) js' :=
    (InUnitBall.trans (C := sc.C') e₁.1.isDistinguished_definingEquation a₁.isDistinguished_definingEquation (inUnitBall_of_isNear e₁.1 c₁ f₁ g₁).symm
      (inUnitBall_of_areCorrespondingPoints jd.tilt' e₁)).of_span_eq d₁.1.symm b₁.1.symm
  have r₂ : InUnitBall V sc.C' (jo₂ (Co.definingEquation p)) jo₂' (js₂ (Cs.definingEquation p)) js₂' :=
    (InUnitBall.trans (C := sc.C') e₂.1.isDistinguished_definingEquation a₂.isDistinguished_definingEquation (inUnitBall_of_isNear e₂.1 c₂ f₂ g₂).symm
      (inUnitBall_of_areCorrespondingPoints jd.tilt' e₂)).of_span_eq d₂.1.symm b₂.1.symm
  rw [Bo, Bs]
  exact ⟨fun r => InUnitBall.trans (C := sc.C') h₂.2.1.isDistinguished_definingEquation h₂.1.isDistinguished_definingEquation (r₁.trans h.2.1.isDistinguished_definingEquation h₂.2.1.isDistinguished_definingEquation r) r₂.symm,
    fun r => (r₁.symm.trans h.1.isDistinguished_definingEquation h₂.1.isDistinguished_definingEquation r).trans h₂.1.isDistinguished_definingEquation h₂.2.1.isDistinguished_definingEquation r₂⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
