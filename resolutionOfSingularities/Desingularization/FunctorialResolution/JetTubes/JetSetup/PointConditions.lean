import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeNormBound
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TruncatedPointsOfTransitions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.UniversalFrames
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

lemma levelExponent_ne_zero : S.innerBound ≠ 0 := by
  obtain ⟨c1, -, -⟩ := S.consts
  omega

private lemma mem_normalization_of_mem (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) {x : S.ParameterAwayLocalization h b}
    (hx : x ∈ S.adjoinedChart h 𝔞 b) : x ∈ S.normalizedChart h 𝔞 b := by
  show IsIntegral (S.adjoinedChart h 𝔞 b) x
  exact isIntegral_algebraMap (R := S.adjoinedChart h 𝔞 b) (x := ⟨x, hx⟩)

private lemma denominator_mul_parameter_mul_inv (h : MvPolynomial (Fin S.L) k) (b : S.DilatationPolynomialRing h) :
    algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) b * algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
      IsLocalization.Away.invSelf (b * S.chartParameter h) = 1 := by
  rw [← map_mul]
  exact IsLocalization.Away.mul_invSelf (b * S.chartParameter h)

private lemma exists_factor_parameter_pow (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) {a : S.DilatationPolynomialRing h} (ha : a ∈ 𝔞) :
    ∃ e : S.normalizedChart h 𝔞 b, S.toNormalizedChart h 𝔞 b a = S.normalizedChartParameter h 𝔞 b ^ S.innerBound * e := by
  refine ⟨⟨algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) * IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound,
    S.mem_normalization_of_mem h 𝔞 b (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))⟩, ?_⟩
  apply Subtype.ext
  show algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) a = algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) ^ S.innerBound *
    (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) * IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound)
  have key : ∀ (α β τ u : S.ParameterAwayLocalization h b), β * τ * u = 1 → α = τ ^ S.innerBound * (α * β ^ S.innerBound * u ^ S.innerBound) := by
    intro α β τ u hu
    calc α = α * (β * τ * u) ^ S.innerBound := by rw [hu, one_pow, mul_one]
      _ = _ := by ring
  rw [(algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b)).map_mul a (b ^ S.innerBound), (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b)).map_pow b S.innerBound]
  exact key _ _ _ _ (S.denominator_mul_parameter_mul_inv h b)

private lemma isUnit_denominator (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    IsUnit (S.toNormalizedChart h 𝔞 b b) := by
  refine IsUnit.of_mul_eq_one ⟨algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
    IsLocalization.Away.invSelf (b * S.chartParameter h), S.mem_normalization_of_mem h 𝔞 b (Algebra.subset_adjoin (Or.inl rfl))⟩ ?_
  apply Subtype.ext
  show algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) b * (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
    IsLocalization.Away.invSelf (b * S.chartParameter h)) = 1
  rw [← mul_assoc]
  exact S.denominator_mul_parameter_mul_inv h b

private theorem eval_ideal_mem_span (h : MvPolynomial (Fin S.L) k)
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (htv : S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b)) :
    ∀ a ∈ 𝔞, y.toAlgHom (S.toNormalizedChart h 𝔞 b a) ∈ Ideal.span {S.tValue ξ ^ S.innerBound} := by
  intro a ha
  have he := (S.exists_factor_parameter_pow h 𝔞 b ha).choose_spec
  have h2 : y.toAlgHom (S.toNormalizedChart h 𝔞 b a) = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ^ S.innerBound * y.toAlgHom (S.exists_factor_parameter_pow h 𝔞 b ha).choose :=
    (congrArg y.toAlgHom he).trans ((map_mul y.toAlgHom _ _).trans (congrArg (· * _) (map_pow y.toAlgHom _ _)))
  have hT : y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ^ S.innerBound ∈ Ideal.span {S.tValue ξ ^ S.innerBound} :=
    htv ▸ Ideal.subset_span (Set.mem_singleton _)
  exact (congrArg (· ∈ Ideal.span {S.tValue ξ ^ S.innerBound}) h2).mpr (Ideal.mul_mem_right _ _ hT)

private theorem parameter_eq_at_point (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) :
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) := by
  have hlift : ∀ x : S.ParameterRing, IsLocalization.Away.lift _ hu
      (algebraMap S.ParameterRing (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) x) = ξ x := fun x =>
    IsLocalization.lift_eq (M := Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ x
  show S.tValue ξ = y.toAlgHom (S.toNormalizedChart h 𝔞 b (S.chartParameter h))
  rw [hc, RingHom.comp_apply]
  erw [h1 S.parameterVariable]
  rw [hlift]
  show ξ (MvPolynomial.X none) = ξ (S.parameterSubstitution S.parameterVariable)
  congr 1
  simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable]

omit [Algebra k κ] in
private lemma awayLift_mk {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] (s : R) [IsLocalization.Away s L]
    (g : R →+* HahnRing κ) (I : Ideal (HahnRing κ)) (hu : IsUnit (g s)) (hu' : IsUnit ((Ideal.Quotient.mk I).comp g s)) :
    IsLocalization.Away.lift (S := L) s hu' = (Ideal.Quotient.mk I).comp (IsLocalization.Away.lift (S := L) s hu) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq, IsLocalization.Away.lift, IsLocalization.lift_eq]
  rfl

set_option maxHeartbeats 6400000 in
private theorem fiberCondition_of_descent (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) :
    S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
      (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
      (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)) := by
  have htv := S.parameter_eq_at_point h φ h1 𝔞 b y ξ hu hc
  have ht1 : hahnNorm (S.tValue ξ) < 1 := by rw [htv]; exact y.hahnNorm_parameter_lt_one
  let I : Ideal (HahnRing κ) := Ideal.span {S.tValue ξ ^ S.innerBound}
  haveI : IsLocalRing (HahnRing κ ⧸ I) := TruncatedLifts.isLocalRing_quotient_pow ht1 S.levelExponent_ne_zero
  let ξ' : S.ParameterRing →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp ξ
  have hu' : IsUnit (ξ' (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := hu.map (Ideal.Quotient.mk I)
  have hlift' : (IsLocalization.Away.lift _ hu').comp φ =
      (Ideal.Quotient.mk I).comp ((IsLocalization.Away.lift _ hu).comp φ) := by
    rw [← RingHom.comp_assoc]
    congr 1
    exact JetSetup.awayLift_mk _ ξ.toRingHom I hu hu'
  refine (h3 (HahnRing κ ⧸ I) ξ' hu' ?_).2 ⟨fun a ha => ?_, ?_⟩
  · show Ideal.Quotient.mk I (S.tValue ξ) ^ S.innerBound = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · rw [RingHom.mem_ker, hlift', RingHom.comp_apply, ← hc, Ideal.Quotient.eq_zero_iff_mem]
    exact S.eval_ideal_mem_span h 𝔞 b y ξ htv a ha
  · apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hb)
    rw [hlift', RingHom.comp_apply, ← hc]
    exact ((S.isUnit_denominator h 𝔞 b).map y.toAlgHom).map _

private theorem exists_unit_chart_of_fiberCondition (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht1 : hahnNorm (S.tValue ξ) < 1) (hInFF : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
      (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
      (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))) :
    ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
      IsUnit (S.uValues ξ i * S.uValues ξ j) := by
  have hM0 := S.levelExponent_ne_zero
  let I : Ideal (HahnRing κ) := Ideal.span {S.tValue ξ ^ S.innerBound}
  haveI : IsLocalRing (HahnRing κ ⧸ I) := TruncatedLifts.isLocalRing_quotient_pow ht1 hM0
  let ξ' : S.ParameterRing →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp ξ
  obtain ⟨lam, hlam, hfl⟩ := hInFF
  have hx : ∀ l, lam.coords l = Ideal.Quotient.mk I (S.uValues ξ l) := by
    intro l
    rw [hlam, S.frameCoordinates_eq_eval, S.frameCoordinates_eq_eval]
    rfl
  obtain ⟨i, j, ⟨a', hi⟩, ⟨b', hj⟩, hij⟩ := lam.coords_spec
  refine ⟨i, j, a', b', hi, hj, TruncatedLifts.isUnit_of_isUnit_mk ht1 hM0 ?_⟩
  rw [map_mul, ← hx, ← hx]
  exact hij

private theorem idealNorm_le_of_fiberCondition (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht1 : hahnNorm (S.tValue ξ) < 1) (hInFF : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
      (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
      (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
    (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (ht0' : S.tValue ξ ≠ 0) (ht1' : hahnNorm (S.tValue ξ) < 1) :
    supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0' ht1' hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ) ^ S.innerBound := by
  have ht0 := ht0'
  have hM0 := S.levelExponent_ne_zero
  let I : Ideal (HahnRing κ) := Ideal.span {S.tValue ξ ^ S.innerBound}
  haveI : IsLocalRing (HahnRing κ ⧸ I) := TruncatedLifts.isLocalRing_quotient_pow ht1 hM0
  let ξ' : S.ParameterRing →ₐ[k] HahnRing κ ⧸ I := (Ideal.Quotient.mkₐ k I).comp ξ
  obtain ⟨lam, hlam, hfl⟩ := hInFF
  have hx : ∀ l, lam.coords l = Ideal.Quotient.mk I (S.uValues ξ l) := by
    intro l
    rw [hlam, S.frameCoordinates_eq_eval, S.frameCoordinates_eq_eval]
    rfl
  obtain ⟨e, he⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.recover_points_from_jets k A K Q q m S.truncatedJetMap S.jetData S.jetElements S.isJetOf S.presented (HahnRing κ ⧸ I)
    (S.baseMap ξ').toRingHom
  set Pb := (e.symm lam).1 with hPb
  have hPbl : ∀ l, Pb.eval (Q.generator (S.isJetOf.1 l)) = Ideal.Quotient.mk I (S.uValues ξ l) := by
    intro l
    rw [← he (e.symm lam) l, Equiv.apply_symm_apply, hx]
  have hlev : Pb.LiesOnLevel m := (e.symm lam).2.1
  have hbase : ∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = Ideal.Quotient.mk I (S.baseMap ξ c) :=
    (e.symm lam).2.2
  have e₁ : Q.generator h₁ = Q.generator (S.isJetOf.1 i) := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_congr Q hi.symm rfl _ _
  have e₂ : Q.generator h₂ = Q.generator (S.isJetOf.1 j) := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_congr Q hj.symm rfl _ _
  have hu₂ : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂)) := by
    rw [map_mul, e₁, e₂, hPbl, hPbl, ← map_mul]
    exact hxu.map _
  have hfl' : Pb.eval (Q.generator (Q.piece_step 0 b' h₂)) = Ideal.Quotient.mk I (S.tValue ξ) * Pb.eval (Q.generator h₂) := by
    have h1' := S.eval_generator_shift (S.baseMap ξ').toRingHom Pb.eval hlev hbase j 0 b' hj
    have e₃ : Q.generator (Q.piece_step 0 b' h₂) = Q.generator (Q.piece_step 0 b' (hj ▸ S.isJetOf.1 j)) := rfl
    rw [e₃, h1', e₂]
    have := hfl j 0 b' hj
    simp only [hPbl]
    have hx' : ∀ l, S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ) l =
        Ideal.Quotient.mk I (S.uValues ξ l) := fun l => by
      rw [S.frameCoordinates_eq_eval, S.frameCoordinates_eq_eval]; rfl
    simp only [hx'] at this
    exact this
  set TA := T6.chart i j a' b' hi hj h₁ h₂ with hTA
  set yf := S.chartEvaluation i j (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu with hyf
  let PbC : Q.Chart h₁ h₂ →+* HahnRing κ ⧸ I := IsLocalization.Away.lift (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) hu₂
  have hPbT : PbC (Q.chartParameter h₁ h₂) = Ideal.Quotient.mk I (S.tValue ξ) := S.chartLift_parameter Pb _ h₁ h₂ hu₂ hfl'
  have hmod : ∀ a, Ideal.Quotient.mk I (yf a) = PbC (TA.embeddingData.restriction a) := by
    have H : (Ideal.Quotient.mk I).comp yf.toRingHom = PbC.comp TA.embeddingData.restriction.toRingHom := by
      apply IsLocalization.ringHom_ext
        (Submonoid.powers (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
      apply RingHom.ext
      intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [chartEvaluation_algebraMap, TA.embeddingData_map]
      exact S.ambientEvaluation_mod (S.baseMap ξ).toRingHom (S.tValue ξ) (S.uValues ξ) I Pb hlev hbase hPbl h₁ h₂ hu₂ hfl' z
    intro a
    exact DFunLike.congr_fun H a
  show supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0' ht1' hxu) (TA.embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound
  unfold supNorm
  apply csSup_le (Set.Nonempty.image _ ⟨0, (TA.embeddingData.vanishingIdeal S.innerBound).zero_mem⟩)
  rintro _ ⟨a, ha, rfl⟩
  have ha' : TA.embeddingData.restriction a ∈ Ideal.span {TA.fiberData.parameter ^ S.innerBound} := ha
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton.1 ha'
  have hz : Ideal.Quotient.mk I (S.tValue ξ ^ S.innerBound) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have h0 : Ideal.Quotient.mk I (yf a) = 0 := by
    rw [hmod, hc', map_mul, map_pow, TA.fiberData_parameter, hPbT, ← map_pow, hz, zero_mul]
  have h0' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  rw [HahnNorm.dvd_iff_hahnNorm_le (pow_ne_zero _ ht0), TruncatedLifts.norm_pow] at h0'
  exact h0'

private theorem pointConditions_of_descent (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) :
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ∧
    (∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
      IsUnit (S.uValues ξ i * S.uValues ξ j)) ∧
    ∀ (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
      (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
      (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1),
      supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
        hahnNorm (S.tValue ξ) ^ S.innerBound := by
  have htv := S.parameter_eq_at_point h φ h1 𝔞 b y ξ hu hc
  have ht1 : hahnNorm (S.tValue ξ) < 1 := by rw [htv]; exact y.hahnNorm_parameter_lt_one
  have hIn := S.fiberCondition_of_descent h φ h1 𝔞 𝔟 h3 b hb y ξ hu hc
  exact ⟨htv, S.exists_unit_chart_of_fiberCondition ξ ht1 hIn, fun T6 i j a' b' hi hj h₁ h₂ hxu ht0 ht1' =>
    S.idealNorm_le_of_fiberCondition ξ ht1 hIn T6 hi hj h₁ h₂ hxu ht0 ht1'⟩

section

def IdealFactorsThroughParameter : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) {a : S.DilatationPolynomialRing h} (ha : a ∈ 𝔞),
    ∃ e : S.normalizedChart h 𝔞 b, S.toNormalizedChart h 𝔞 b a = S.normalizedChartParameter h 𝔞 b ^ S.innerBound * e

theorem idealFactorsThroughParameter : S.IdealFactorsThroughParameter := S.exists_factor_parameter_pow

def DenominatorIsUnit : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h), IsUnit (S.toNormalizedChart h 𝔞 b b)

theorem denominatorIsUnit : S.DenominatorIsUnit := S.isUnit_denominator

def ParameterAtPoint : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z),
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b)

theorem parameterAtPoint : S.ParameterAtPoint (κ := κ) := S.parameter_eq_at_point

def FiberConditionAtPoint : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z),
    S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))

theorem fiberConditionAtPoint : S.FiberConditionAtPoint (κ := κ) := S.fiberCondition_of_descent

def TubeOfFiberCondition : Prop :=
  ∀ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht1 : hahnNorm (S.tValue ξ) < 1) (hInFF : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))),
    ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
      IsUnit (S.uValues ξ i * S.uValues ξ j)

theorem tubeOfFiberCondition : S.TubeOfFiberCondition (κ := κ) := S.exists_unit_chart_of_fiberCondition

def IdealNormBoundOfFiberCondition : Prop :=
  ∀ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht1 : hahnNorm (S.tValue ξ) < 1) (hInFF : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
    (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
      (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
      (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (ht0' : S.tValue ξ ≠ 0) (ht1' : hahnNorm (S.tValue ξ) < 1),
    supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0' ht1' hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ) ^ S.innerBound

theorem idealNormBoundOfFiberCondition : S.IdealNormBoundOfFiberCondition (κ := κ) := S.idealNorm_le_of_fiberCondition

def PointConditions : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟) (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z),
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ∧
    (∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
      IsUnit (S.uValues ξ i * S.uValues ξ j)) ∧
    ∀ (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
      (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
      (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1),
      supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
        hahnNorm (S.tValue ξ) ^ S.innerBound

theorem pointConditions : S.PointConditions (κ := κ) := S.pointConditions_of_descent

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
