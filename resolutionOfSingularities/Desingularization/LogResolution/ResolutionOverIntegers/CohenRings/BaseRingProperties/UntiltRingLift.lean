import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.MatchedCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.IntegralityAtCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem exists_ringHom_lift_of_injective {R B C : Type u} [CommRing R] [CommRing B] [CommRing C] (f : R →+* C) (g : B →+* C) (hg : Function.Injective g)
    (h : ∀ x, ∃ y, g y = f x) : ∃ f' : R →+* B, ∀ x, g (f' x) = f x := by
  choose k hk using h
  exact ⟨⟨⟨⟨k, hg (by simp [hk])⟩, fun x y => hg (by simp [hk])⟩, hg (by simp [hk]), fun x y => hg (by simp [hk])⟩, hk⟩

theorem untiltRingNorm_quotEquivOfEq {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (e : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : UntiltRing V ξ) :
    untiltRingNorm V ξ' (Ideal.quotEquivOfEq e x) = untiltRingNorm V ξ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotEquivOfEq_mk, untiltRingNorm_mk V hξ, untiltRingNorm_mk V hξ', untiltNorm_congr V e]

theorem isChartFreeNear_of_span_eq {R : Type u} [CommRing R] {I : Ideal R} {ξ ξ' ζ ζ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ')
    (hζ : IsDistinguished V ζ)
    (hζ' : IsDistinguished V ζ') (e : Ideal.span {ξ} = Ideal.span {ξ'}) (f : Ideal.span {ζ} = Ideal.span {ζ'}) {η : R →+* UntiltRing V ξ}
    {θ : R →+* UntiltRing V ζ} {η' : R →+* UntiltRing V ξ'} {θ' : R →+* UntiltRing V ζ'} (h1 : ∀ x, η' x = Ideal.quotEquivOfEq e (η x))
    (h2 : ∀ x, θ' x = Ideal.quotEquivOfEq f (θ x)) (h : IsChartFreeNear V I ξ η ζ θ) : IsChartFreeNear V I ξ' η' ζ' θ' := by
  obtain ⟨ϖ, a, b, c, d⟩ := h
  refine ⟨ϖ, a, fun x hx => by rw [h1, untiltRingNorm_quotEquivOfEq hξ hξ']; exact b x hx, fun x hx => by rw [h2, untiltRingNorm_quotEquivOfEq hζ hζ']; exact c x hx,
    fun x wP wQ u v => d x wP wQ ((Ideal.quotEquivOfEq e).injective (u.trans (h1 x)))
      ((Ideal.quotEquivOfEq f).injective (v.trans (h2 x)))⟩

theorem untiltNorm_lt_one_of_map_mem_span {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ϖ : O} (hϖ : V.v ϖ < 1) {x : WittVector p O}
    (hx : WittVector.constantCoeff x ∈ Ideal.span {ϖ}) :
    untiltNorm V ξ x < 1 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 (EveryPointCorrespondsToTilt.mem_span_teichmuller_natCast_of_constantCoeff_mem ϖ x hx)
  obtain ⟨h1, h2, h3, -, -, h6, -, -, -, -, h11⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  refine (h3 _ _).trans_lt (max_lt ?_ ?_)
  · rw [h2, h1]; exact (mul_le_of_le_one_left' (h6 a)).trans_lt hϖ
  · rw [h2]; exact (mul_le_of_le_one_left' (h6 b)).trans_lt h11

noncomputable def untiltRingLiftOfEqP (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (e : ξ = p) : UntiltRing V ξ →+* O :=
  Ideal.Quotient.lift _ WittVector.constantCoeff fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [e, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]

theorem untiltRingNorm_eq_valuation_untiltRingLiftOfEqP {ξ : WittVector p O} (e : ξ = p) (x : UntiltRing V ξ) : untiltRingNorm V ξ x = V.v (untiltRingLiftOfEqP V e x) := by
  subst e
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V (isDistinguished_p V), untiltNorm_p]; rfl

theorem untiltRingLiftOfEqP_bijective {ξ : WittVector p O} (e : ξ = p) : Function.Bijective (untiltRingLiftOfEqP V e) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c => ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p c), ?_⟩⟩
  · exact (untiltRingNorm_eq_zero_iff V (e ▸ isDistinguished_p V) x).1 (by rw [untiltRingNorm_eq_valuation_untiltRingLiftOfEqP e, hx, map_zero])
  · exact WittVector.teichmuller_coeff_zero p c

theorem map_definingEquation_tiltChart {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (j : S →+* WittVector p O) :
    j ((tiltChart C).definingEquation p) = p := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance.tiltChart_definingEquation, map_natCast]

variable {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ} {s₀ : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] {jj : ℕ}
  {F : EquivariantBoundaryVariety Λ K jj} {Fb : EquivariantBoundaryVariety κ Kb jj} {red : Λ →+* κ} {D : DoubleChart p Λ K κ Kb} {T : Finset K} {Tb : Finset Kb}
  (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (h : DoubleChartHypotheses V t F Fb red D T Tb)

theorem untiltSide_isExtension_of_eval {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hP : D.IsChartLift V P j) {R : Subalgebra Λ K}
    {ηP : R →+* UntiltRing V P.ξ}
    (hη : ∀ (x : R) (hx : (x : K) ∈ P.R), algebraMap _ (UntiltField V P.ξ) (ηP x) = P.η ⟨x, hx⟩) :
    (untiltSide hB bx h).IsExtension V j ((Ideal.quotEquivOfEq hP.2.2.2.1.symm).toRingHom.comp ηP) := fun a ha s hs => by
  have := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) _ P.dist).2.1
  have e := IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) ((hη ⟨a, ha⟩ (hP.1 a)).trans (hP.2.2.2.2 a s hs))
  exact congrArg (Ideal.quotEquivOfEq hP.2.2.2.1.symm) e

theorem untiltSide_isCenter_and_eq_of_isExtension (po : (untiltSide hB bx h).HasCenters V) {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hP : D.IsChartLift V P j)
    {R : Subalgebra Λ K}
    (hc : (untiltSide hB bx h).IsCenter V j R) {η : R →+* UntiltRing V (j (D.C.definingEquation p))} (hη : (untiltSide hB bx h).IsExtension V j η) :
    TorusQuotientLogRegularity.IsCenter P R ∧ ∀ (x : R) (hx : (x : K) ∈ P.R),
      algebraMap _ (UntiltField V P.ξ) (Ideal.quotEquivOfEq hP.2.2.2.1 (η x)) = P.η ⟨x, hx⟩ := by
  obtain ⟨-, w, hw, c⟩ := (isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h po hP R).2 hc
  have hu : TorusQuotientLogRegularity.IsCenter P R := ⟨hw.1 ▸ c.1, fun f hf => hw.2 f ▸ c.2 f hf⟩
  obtain ⟨-, _, -, -, -, -, h7⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) _ P.dist
  obtain ⟨ηP, hηP⟩ := exists_ringHom_lift_of_injective (P.η.comp (Subalgebra.inclusion hu.1).toRingHom) (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))
    (IsFractionRing.injective _ _) fun x => (h7 _).1 (by
      have := (hu.2 x x.2).1
      rw [UntiltPoint.seminorm, dif_pos (hu.1 x.2)] at this
      exact_mod_cast this)
  refine ⟨hu, fun x hx => ?_⟩
  rw [po.extUniq j R η _ hP.2.1 hc hη (untiltSide_isExtension_of_eval hB bx h hP fun x _ => hηP x)]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ηP x)
  rw [← show algebraMap _ (UntiltField V P.ξ) (ηP x) = P.η ⟨x, hx⟩ from hηP x, RingHom.comp_apply, ← ha]; rfl

theorem untiltSide_inUnitBall_iff (po : (untiltSide hB bx h).HasCenters V) {P Q : UntiltPoint V Λ K t} {j j₂ : D.S →+* WittVector p O} (hP : D.IsChartLift V P j)
    (hQ : D.IsChartLift V Q j₂) {R : Subalgebra Λ K} (hc : (untiltSide hB bx h).IsCenter V j R) :
    LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback F.X F.π) (normalizedBlowup (spec D.R) fun R' => spanIn R' (T : Set K)) P Q ↔ (untiltSide hB bx h).InUnitBall V R j j₂ := by
  have eπ := pullback_eq_boundaryIdeal_of_mem_blowupModel (untiltSide hB bx h) F h.sub h.pi po hc.1
  have nrm : ∀ {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hP : D.IsChartLift V P j) (x : UntiltRing V (j (D.C.definingEquation p)))
      (c : WittVector p O),
      untiltFieldNorm V P.ξ (algebraMap _ (UntiltField V P.ξ) (Ideal.quotEquivOfEq hP.2.2.2.1 x) - algebraMap (UntiltRing V P.ξ) _ (Ideal.Quotient.mk _ c)) =
        untiltRingNorm V _ (x - Ideal.Quotient.mk _ c) := fun {P j} hP x c => by
    rw [← map_sub, ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) _ P.dist).2.2.2.2.2.1, ← untiltRingNorm_quotEquivOfEq hP.2.2.1 P.dist hP.2.2.2.1, map_sub,
      Ideal.quotEquivOfEq_mk]
  constructor
  · rintro ⟨R₁, hR₁, ⟨u1, u2, -⟩, ⟨ηP, ηQ, a1, a2, hn⟩, hm⟩
    have cen : ∀ {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O}, D.IsChartLift V P j → TorusQuotientLogRegularity.IsCenter P R₁ →
        (untiltSide hB bx h).IsCenter V j R₁ :=
      fun {P j} hP u => (exists_over_untiltPoint hB P).elim fun w hw => (isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h po hP R₁).1 ⟨hR₁, w, hw, BoundaryTubeSeminorm.isCenteredAt_of_liesOver_of_isCenter V hw u⟩
    obtain rfl := po.uniq j _ _ hP.2.1 hc (cen hP u1)
    have x1 := untiltSide_isExtension_of_eval hB bx h hP a1
    have x2 := untiltSide_isExtension_of_eval hB bx h hQ a2
    refine ⟨hc, cen hQ u2, _, _, x1, x2, ?_, fun μ hμ => ?_⟩
    · rw [← eπ]; exact isChartFreeNear_of_span_eq P.dist hP.2.2.1 Q.dist hQ.2.2.1 hP.2.2.2.1.symm hQ.2.2.2.1.symm (fun _ => rfl) (fun _ => rfl) hn
    · obtain ⟨c, c0, c1, c2⟩ := hm μ (by unfold boundaryMonoid at hμ ⊢; rwa [eπ]) (u1.1 μ.2) (u2.1 μ.2)
      rw [← (untiltSide_isCenter_and_eq_of_isExtension hB bx h po hP hc x1).2, nrm hP] at c1
      rw [← (untiltSide_isCenter_and_eq_of_isExtension hB bx h po hQ (cen hQ u2) x2).2, nrm hQ] at c2
      exact ⟨c, c0, c1, c2⟩
  · rintro ⟨-, hc₂, η₁, η₂, x1, x2, hn, hm⟩
    obtain ⟨u1, a1⟩ := untiltSide_isCenter_and_eq_of_isExtension hB bx h po hP hc x1
    obtain ⟨u2, a2⟩ := untiltSide_isCenter_and_eq_of_isExtension hB bx h po hQ hc₂ x2
    refine ⟨R, hc.1, ⟨u1, u2, fun f hf hf' hR a ha => ?_⟩, ⟨(Ideal.quotEquivOfEq hP.2.2.2.1).toRingHom.comp η₁,
      (Ideal.quotEquivOfEq hQ.2.2.2.1).toRingHom.comp η₂, a1, a2, ?_⟩, fun μ hμ hf hf' => ?_⟩
    · obtain ⟨ϖ, hϖ, -, -, d⟩ := hn
      have := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) _ P.dist).2.1
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (η₂ ⟨f, hR⟩)
      have ea : Ideal.Quotient.mk _ a = η₁ ⟨f, hR⟩ := (Ideal.quotEquivOfEq hP.2.2.2.1).injective
        (IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) (ha.trans (a1 ⟨f, hR⟩ hf).symm))
      rw [← a2 ⟨f, hR⟩ hf', nrm hQ, ← hb, ← map_sub, untiltRingNorm_mk V hQ.2.2.1]
      refine untiltNorm_lt_one_of_map_mem_span hQ.2.2.1 hϖ ?_
      rw [map_sub, ← neg_sub]; exact neg_mem (d _ a b ea hb)
    · rw [eπ]; exact isChartFreeNear_of_span_eq hP.2.2.1 P.dist hQ.2.2.1 Q.dist hP.2.2.2.1 hQ.2.2.2.1 (fun _ => rfl) (fun _ => rfl) hn
    · obtain ⟨c, c0, c1, c2⟩ := hm ⟨μ, hμ.1⟩ (by unfold boundaryMonoid at hμ ⊢; rwa [← eπ])
      exact ⟨c, c0, by rw [← a1 ⟨μ, hμ.1⟩ hf, nrm hP]; exact c1, by rw [← a2 ⟨μ, hμ.1⟩ hf', nrm hQ]; exact c2⟩

theorem tiltSide_le_support_and_eq_of_isExtension (po : (tiltSide hB bx h).HasCenters V) {P : TiltPoint V κ Kb} {j : D.S →+* WittVector p O}
    (hj : LiesOnChart V (tiltChart D.C) j)
    (hP : D.IsChartForm V P ((WittVector.constantCoeff).comp j)) {R : Subalgebra κ Kb} (hc : (tiltSide hB bx h).IsCenter V j R)
    {η : R →+* UntiltRing V (j ((tiltChart D.C).definingEquation p))} (hη : (tiltSide hB bx h).IsExtension V j η) :
    R ≤ P.R ∧ ∀ (x : R) (hx : (x : Kb) ∈ P.R), P.η ⟨x, hx⟩ = algebraMap O _ (untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j) (η x)) := by
  obtain ⟨-, w, hw, c⟩ := (isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h po hj hP R).2 hc
  have hle : R ≤ P.R := hw.1 ▸ c.1
  have := ExistsTiltPointOfChartPoint.isDomain V
  obtain ⟨θ, hθ⟩ := exists_ringHom_lift_of_injective (P.η.comp (Subalgebra.inclusion hle).toRingHom) (algebraMap O (FractionRing O))
    (IsFractionRing.injective _ _) fun x => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltIntegrality.exists_eq_algebraMap_of_fractionNorm_le_one V _ (by
      have := (c.2 x x.2).1
      rw [hw.2, TiltPoint.seminorm, dif_pos (hle x.2)] at this
      exact_mod_cast this)).imp fun _ e => e.symm
  let E := RingEquiv.ofBijective _ (untiltRingLiftOfEqP_bijective (V := V) (map_definingEquation_tiltChart D.C j))
  refine ⟨hle, fun x hx => ?_⟩
  rw [po.extUniq j R η (E.symm.toRingHom.comp θ) hj hc hη fun a ha s hs => E.symm_apply_eq.2
    (IsFractionRing.injective O (FractionRing O) ((hθ ⟨a, ha⟩).trans (hP.2.2 a s (mk_eq_inclusion_iff.1 hs))))]
  exact (hθ x).symm.trans (congrArg _ (E.apply_symm_apply _).symm)

theorem sameUnitDisk_iff_tiltSide_ball (po : (tiltSide hB bx h).HasCenters V) {P Q : TiltPoint V κ Kb} {j j₂ : D.S →+* WittVector p O}
    (hj : LiesOnChart V (tiltChart D.C) j)
    (hj₂ : LiesOnChart V (tiltChart D.C) j₂) (hP : D.IsChartForm V P ((WittVector.constantCoeff).comp j))
    (hQ : D.IsChartForm V Q ((WittVector.constantCoeff).comp j₂))
    {R : Subalgebra κ Kb} (hc : (tiltSide hB bx h).IsCenter V j R) :
    InTiltUnitBall (V := V) (pullback Fb.X Fb.π) (normalizedBlowup (spec D.Rb) fun R' => spanIn R' (Tb : Set Kb)) P Q ↔ (tiltSide hB bx h).InUnitBall V R j j₂ := by
  have eπ := pullback_eq_boundaryIdeal_of_mem_blowupModel (tiltSide hB bx h) Fb h.subb h.pib po hc.1
  have val : ∀ {P : TiltPoint V κ Kb} {x : Kb} (hx : x ∈ P.R) {a : O}, P.η ⟨x, hx⟩ = algebraMap O _ a → P.seminorm x = V.v a :=
    fun {P x} hx a e => by rw [TiltPoint.seminorm, dif_pos hx, e, NormFunctionTransfer.fractionNorm_algebraMap]
  have tm : ∀ {ξ : WittVector p O} (e : ξ = p) (x : UntiltRing V ξ) (c : O),
      untiltRingNorm V ξ (x - Ideal.Quotient.mk _ (WittVector.teichmuller p c)) = V.v (untiltRingLiftOfEqP V e x - c) := fun e x c => by
    rw [untiltRingNorm_eq_valuation_untiltRingLiftOfEqP e, map_sub, show untiltRingLiftOfEqP V e (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) = c from
      WittVector.teichmuller_coeff_zero p c]
  constructor
  · rintro ⟨R₁, hR₁, u1, u2, ⟨ϖ, hϖ, b1, b2⟩, hm⟩
    obtain rfl := po.uniq j _ _ hj hc ((isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h po hj hP R₁).1 ⟨hR₁, u1⟩)
    have hc₂ := (isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h po hj₂ hQ R).1 ⟨hR₁, u2⟩
    obtain ⟨η₁, x1⟩ := po.ext j R hj hc
    obtain ⟨η₂, x2⟩ := po.ext j₂ R hj₂ hc₂
    obtain ⟨l1, a1⟩ := tiltSide_le_support_and_eq_of_isExtension hB bx h po hj hP hc x1
    obtain ⟨l2, a2⟩ := tiltSide_le_support_and_eq_of_isExtension hB bx h po hj₂ hQ hc₂ x2
    have sp : ∀ (a : R →+* O), (∀ x : R, (x : Kb) ∈ pullback Fb.X Fb.π R → V.v (a x) ≤ V.v ϖ) →
        ∀ x ∈ Ideal.span {x : R | (x : Kb) ∈ (tiltSide hB bx h).boundaryIdeal R}, V.v (a x) ≤ V.v ϖ := fun a ha x hx =>
      v_le_of_mem_span_singleton V ((Ideal.span_le (I := (Ideal.span {ϖ}).comap a)).2
        (fun y hy => Ideal.mem_span_singleton.2 (V.dvd_of_le _ _ (ha y (eπ ▸ hy)))) hx)
    refine ⟨hc, hc₂, η₁, η₂, x1, x2, ⟨ϖ, hϖ, fun x hx => ?_, fun x hx => ?_, fun a wP wQ e1 e2 => ?_⟩, fun μ hμ => ?_⟩
    · rw [untiltRingNorm_eq_valuation_untiltRingLiftOfEqP (map_definingEquation_tiltChart D.C j)]
      exact sp ((untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j)).comp η₁) (fun y hy => by exact_mod_cast val _ (a1 y (l1 y.2)) ▸ (b1 y hy).1) x hx
    · rw [untiltRingNorm_eq_valuation_untiltRingLiftOfEqP (map_definingEquation_tiltChart D.C j₂)]
      exact sp ((untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j₂)).comp η₂) (fun y hy => by exact_mod_cast val _ (a2 y (l2 y.2)) ▸ (b1 y hy).2) x hx
    · have := b2 a (l1 a.2) (l2 a.2) a.2
      rw [a1, a2, ← map_sub, NormFunctionTransfer.fractionNorm_algebraMap, ← e1, ← e2] at this
      rw [← neg_sub]
      exact neg_mem (Ideal.mem_span_singleton.2 (V.dvd_of_le _ _ (by exact_mod_cast this)))
    · have := hm μ (by unfold boundaryMonoid at hμ ⊢; rwa [eπ]) (l1 μ.2) (l2 μ.2)
      rw [val _ (a1 μ (l1 μ.2)), a1, a2, ← map_sub, NormFunctionTransfer.fractionNorm_algebraMap] at this
      have h3 : V.v (untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j₂) (η₂ μ) - untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j) (η₁ μ)) < V.v (untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j) (η₁ μ)) := by
        exact_mod_cast this
      have h4 := lt_of_le_of_lt zero_le h3
      exact ⟨untiltRingLiftOfEqP V (map_definingEquation_tiltChart D.C j) (η₁ μ), fun e => by rw [e, map_zero] at h4; exact lt_irrefl _ h4,
        by rw [tm (map_definingEquation_tiltChart D.C j), sub_self, map_zero]; exact h4,
        by rw [tm (map_definingEquation_tiltChart D.C j₂)]; exact h3⟩
  · rintro ⟨-, hc₂, η₁, η₂, x1, x2, ⟨ϖ, hϖ, b1, b2, b3⟩, hm⟩
    obtain ⟨l1, a1⟩ := tiltSide_le_support_and_eq_of_isExtension hB bx h po hj hP hc x1
    obtain ⟨l2, a2⟩ := tiltSide_le_support_and_eq_of_isExtension hB bx h po hj₂ hQ hc₂ x2
    refine ⟨R, hc.1, ((isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h po hj hP R).2 hc).2, ((isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h po hj₂ hQ R).2 hc₂).2, ⟨ϖ, hϖ, fun f hf => ?_,
      fun f hf hf' hR => ?_⟩, fun μ hμ hf hf' => ?_⟩
    · rw [eπ] at hf
      have hR : f ∈ R := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (po.pi R hc.1 ▸ hf)
        exact R.mul_mem c.2 (po.le R hc.1 D.πRb.2)
      have c1 := b1 ⟨f, hR⟩ (Ideal.subset_span hf)
      have c2 := b2 ⟨f, hR⟩ (Ideal.subset_span hf)
      rw [untiltRingNorm_eq_valuation_untiltRingLiftOfEqP (map_definingEquation_tiltChart D.C _)] at c1 c2
      rw [val _ (a1 ⟨f, hR⟩ (l1 hR)), val _ (a2 ⟨f, hR⟩ (l2 hR))]
      exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
    · obtain ⟨wP, e1⟩ := Ideal.Quotient.mk_surjective (η₁ ⟨f, hR⟩)
      obtain ⟨wQ, e2⟩ := Ideal.Quotient.mk_surjective (η₂ ⟨f, hR⟩)
      rw [a1 ⟨f, hR⟩, a2 ⟨f, hR⟩, ← map_sub, NormFunctionTransfer.fractionNorm_algebraMap, ← e1, ← e2, Valuation.map_sub_swap]
      exact_mod_cast v_le_of_mem_span_singleton V (b3 _ wP wQ e1 e2)
    · obtain ⟨c, -, c1, c2⟩ := hm ⟨μ, hμ.1⟩ (by unfold boundaryMonoid at hμ ⊢; rwa [← eπ])
      rw [tm (map_definingEquation_tiltChart D.C _)] at c1 c2
      rw [val _ (a1 ⟨μ, hμ.1⟩ hf), a1 ⟨μ, hμ.1⟩, a2 ⟨μ, hμ.1⟩, ← map_sub, NormFunctionTransfer.fractionNorm_algebraMap, V.v.map_eq_of_sub_lt c1,
        ← sub_sub_sub_cancel_right _ _ c]
      exact_mod_cast V.v.map_sub_lt c2 c1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
