import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OpenUnitBallIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem eval_mul_eval_of_mul_eq (P : UntiltPoint Vp Λ K t) {f b a : K} (hf : f ∈ P.R) (hb : b ∈ P.R) (ha : a ∈ P.R) (e : f * b = a) :
    P.η ⟨f, hf⟩ * P.η ⟨b, hb⟩ = P.η ⟨a, ha⟩ := by
  rw [← map_mul]
  congr 1
  exact Subtype.ext e

theorem algebraMap_untiltRing_untiltField_injective (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) :
    Function.Injective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) := by
  have := (hCy _ P.dist).2.1
  exact IsFractionRing.injective _ _

theorem untiltNorm_eq_one_of_hasSameCenter (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P₂ : UntiltPoint Vp Λ K t} {j₁ j₂ : c.S →+* WittVector p O}
    {τ₂ : Fin c.n → O} (hL₂ : IsChartLift c (AlgHom.id Λ K) P₂ j₂ τ₂) (hHasSameCenter : HasSameCenter Vp j₁ j₂)
    (hd₁ : IsDistinguished Vp (j₁ (c.C.definingEquation p))) {b : c.A} {y : c.S} (hy : Ideal.Quotient.mk _ y = c.fch.ι b)
    (hb : b ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd₁ c.A (residueOfChart Vp c j₁)) : untiltNorm Vp P₂.ξ (j₂ y) = 1 := by
  have hd₂ : IsDistinguished Vp (j₂ (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j₂ τ₂ hL₂.2.1
  rw [mem_openUnitBallIdeal_iff hCy c hd₁ b y hy] at hb
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hL₂)]
  refine le_antisymm ((ChartDistanceProperties.untiltNormIsValuation Vp _ hd₂).2.2.2.2.2.1 _) (not_lt.1 fun h => hb ?_)
  exact (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff_of_hasSameCenter hHasSameCenter hd₁ hd₂ y).1 h

theorem untiltFieldNorm_eval_sub_lt_one_of_hasSameCenter (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P₁ P₂ : UntiltPoint Vp Λ K t} {j₁ j₂ : c.S →+* WittVector p O}
    {τ₁ τ₂ : Fin c.n → O} (hL₁ : IsChartLift c (AlgHom.id Λ K) P₁ j₁ τ₁) (hL₂ : IsChartLift c (AlgHom.id Λ K) P₂ j₂ τ₂)
    (hHasSameCenter : HasSameCenter Vp j₁ j₂) (hd₁ : IsDistinguished Vp (j₁ (c.C.definingEquation p))) (f : K) (h₁ : f ∈ P₁.R) (h₂ : f ∈ P₂.R)
    (hf : f ∈ localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd₁ c.A (residueOfChart Vp c j₁))) (a : WittVector p O)
    (ha : algebraMap (UntiltRing Vp P₁.ξ) (UntiltField Vp P₁.ξ) (Ideal.Quotient.mk _ a) = P₁.η ⟨f, h₁⟩) :
    untiltFieldNorm Vp P₂.ξ (P₂.η ⟨f, h₂⟩ - algebraMap (UntiltRing Vp P₂.ξ) (UntiltField Vp P₂.ξ) (Ideal.Quotient.mk _ a)) < 1 := by
  obtain ⟨a', b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt c.A _ inferInstance f hf
  obtain ⟨x, hx⟩ := exists_toQuotient_eq_mk c a'
  obtain ⟨y, hy⟩ := exists_toQuotient_eq_mk c b
  obtain ⟨hx₁, ex₁⟩ := hL₁.2.2 a' x hx
  obtain ⟨hy₁, ey₁⟩ := hL₁.2.2 b y hy
  obtain ⟨hx₂, ex₂⟩ := hL₂.2.2 a' x hx
  obtain ⟨hy₂, ey₂⟩ := hL₂.2.2 b y hy
  have r₁ := eval_mul_eval_of_mul_eq P₁ h₁ hy₁ hx₁ e
  rw [← ha, ← ey₁, ← ex₁, ← map_mul, ← map_mul] at r₁
  have r₁' := algebraMap_untiltRing_untiltField_injective hCy P₁ r₁
  rw [Ideal.Quotient.eq] at r₁'
  have hv1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.v_constantCoeff_lt_one_of_mem_span P₁.dist r₁'
  have hy1 := untiltNorm_eq_one_of_hasSameCenter hCy hL₂ hHasSameCenter hd₁ hy hb
  have key : (P₂.η ⟨f, h₂⟩ - algebraMap (UntiltRing Vp P₂.ξ) (UntiltField Vp P₂.ξ) (Ideal.Quotient.mk _ a)) * P₂.η ⟨_, hy₂⟩ =
      algebraMap (UntiltRing Vp P₂.ξ) (UntiltField Vp P₂.ξ) (Ideal.Quotient.mk _ (j₂ x - a * j₂ y)) := by
    rw [sub_mul, eval_mul_eval_of_mul_eq P₂ h₂ hy₂ hx₂ e, ← ex₂, ← ey₂, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
  have hn := congrArg (untiltFieldNorm Vp P₂.ξ) key
  rw [(hCy _ P₂.dist).2.2.1, ← ey₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy P₂.dist,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy P₂.dist, hy1, mul_one] at hn
  rw [hn, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff P₂.dist, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero]
  have e3 : WittVector.constantCoeff (j₂ x - a * j₂ y) = -WittVector.constantCoeff (a * j₁ y - j₁ x) +
      WittVector.constantCoeff (j₂ x - j₁ x) - WittVector.constantCoeff a * WittVector.constantCoeff (j₂ y - j₁ y) := by
    simp only [map_sub, map_mul]; ring
  rw [e3]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.v_neg_add_sub_mul_lt_one hv1 (hHasSameCenter x) (hHasSameCenter y)

theorem exists_untiltRing_algebraMap_eq_eval_of_isCenter (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) (x : R) :
    ∃ y : UntiltRing Vp P.ξ, algebraMap _ (UntiltField Vp P.ξ) y = P.η (Subalgebra.inclusion hc.1 x) := by
  apply ((hCy _ P.dist).2.2.2.2.2.2 _).1
  have h := (hc.2 x x.2).1
  have hv := seminorm_eq_untiltFieldNorm_eval P (Subalgebra.inclusion hc.1 x)
  rw [Subalgebra.coe_inclusion] at hv
  have h2 : (untiltFieldNorm Vp P.ξ (P.η (Subalgebra.inclusion hc.1 x)) : ℝ) ≤ 1 := by rw [← hv]; exact h
  exact_mod_cast h2

noncomputable def evalAtCenter (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) (x : R) :
    UntiltRing Vp P.ξ :=
  Classical.choose (exists_untiltRing_algebraMap_eq_eval_of_isCenter hCy P hc x)

theorem algebraMap_eq_eval_inclusion (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) (x : R) :
    algebraMap _ (UntiltField Vp P.ξ) (evalAtCenter hCy P hc x) = P.η (Subalgebra.inclusion hc.1 x) :=
  Classical.choose_spec (exists_untiltRing_algebraMap_eq_eval_of_isCenter hCy P hc x)

noncomputable def evalAtCenterRingHom (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) :
    R →+* UntiltRing Vp P.ξ where
  toFun := evalAtCenter hCy P hc
  map_one' := algebraMap_untiltRing_untiltField_injective hCy P (by rw [algebraMap_eq_eval_inclusion, map_one, map_one, map_one])
  map_mul' x y := algebraMap_untiltRing_untiltField_injective hCy P (by rw [algebraMap_eq_eval_inclusion, map_mul, map_mul, map_mul, algebraMap_eq_eval_inclusion, algebraMap_eq_eval_inclusion])
  map_zero' := algebraMap_untiltRing_untiltField_injective hCy P (by rw [algebraMap_eq_eval_inclusion, map_zero, map_zero, map_zero])
  map_add' x y := algebraMap_untiltRing_untiltField_injective hCy P (by rw [algebraMap_eq_eval_inclusion, map_add, map_add, map_add, algebraMap_eq_eval_inclusion, algebraMap_eq_eval_inclusion])

theorem algebraMap_eq_eval_of_mem_support (hCy : UntiltFieldIsValued Vp) (P : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (hc : IsCenter P R) (x : R)
    (h : (x : K) ∈ P.R) : algebraMap _ (UntiltField Vp P.ξ) (evalAtCenterRingHom hCy P hc x) = P.η ⟨x, h⟩ :=
  algebraMap_eq_eval_inclusion hCy P hc x

theorem toQuotient_prod_pow_eq_mk (c : ZariskiChart p π U) :
    c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ c.C.monomial := by
  rw [map_prod, StrictLogChart.monomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, c.hx i]

theorem untiltNorm_monomial_le_monomialValue {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : IsLift Vp C j τ) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) :
    untiltNorm Vp ξ (j C.monomial) ≤ Vp.v (MaxByValuation.monomialValue C τ) := by
  obtain ⟨W, hW⟩ := MaxByValuation.exists_monomial_eq_teichmuller_mul hj
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [hW, hN.2.1, hN.1]
  exact mul_le_of_le_one_right (by positivity) (hN.2.2.2.2.2.1 W)

theorem untiltRingNorm_le_of_monomialValue_le (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) {q : Ideal c.A} (hq : q.IsPrime)
    (hc : IsCenter P (localizationAt c.A q)) {ϖ : O} (hle : Vp.v (MaxByValuation.monomialValue c.C τ) ≤ Vp.v ϖ) :
    ∀ x ∈ Ideal.span {x : localizationAt c.A q | (x : K) ∈ π (localizationAt c.A q)},
      untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc x) ≤ Vp.v ϖ := by
  have hd : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  have hRA : localizationAt c.A q ∈ spec c.A := ⟨q, hq, rfl⟩
  set gA : c.A := ∏ i, c.xA i ^ c.C.α i with hgA
  set g : localizationAt c.A q := ⟨(gA : K), le_localizationAt _ _ gA.2⟩ with hg
  have hgv : untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc g) ≤ Vp.v ϖ := by
    have h1 := (hCy _ P.dist).2.2.2.2.2.1 (evalAtCenterRingHom hCy P hc g)
    rw [algebraMap_eq_eval_of_mem_support hCy P hc g (hc.1 g.2)] at h1
    have h2 := seminorm_eq_untiltFieldNorm_eval P ⟨g, hc.1 g.2⟩
    rw [h1] at h2
    have h3 := seminorm_eq_of_isChartLift hCy hL gA c.C.monomial (toQuotient_prod_pow_eq_mk c).symm
    have h4 : (untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc g) : ℝ) = untiltNorm Vp (j (c.C.definingEquation p)) (j c.C.monomial) := by
      rw [← h2]; exact h3
    have h5 := untiltNorm_monomial_le_monomialValue hL.2.1 hd
    have h6 : (untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc g) : ℝ) ≤ Vp.v ϖ := by rw [h4]; exact_mod_cast h5.trans hle
    exact_mod_cast h6
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hx' : (x : K) ∈ spanIn (localizationAt c.A q) {((gA : c.A) : K)} := by rw [← c.pi _ hRA]; exact hx
    have hx'' : (x : K) ∈ Submodule.span (localizationAt c.A q) {((gA : c.A) : K)} := hx'
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx''
    have e : x = r * g := Subtype.ext (by rw [← hr, Subalgebra.smul_def]; rfl)
    rw [e, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_mul hCy P.dist]
    calc untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc r) * untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc g) ≤ 1 * Vp.v ϖ :=
          mul_le_mul' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy P.dist _) hgv
      _ = Vp.v ϖ := one_mul _
  | zero => rw [map_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_zero hCy P.dist]; positivity
  | add x y _ _ hx hy =>
    rw [map_add]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_add_le_max hCy P.dist _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_mul hCy P.dist]
    calc untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc a) * untiltRingNorm Vp P.ξ (evalAtCenterRingHom hCy P hc x) ≤ 1 * Vp.v ϖ :=
          mul_le_mul' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy P.dist _) hx
      _ = Vp.v ϖ := one_mul _

theorem constantCoeff_sub_mem_span_of_near {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ' : Fin n → O} (hN : IsNear Vp C j j') (hj' : IsLift Vp C j' τ') :
    ∃ ϖ0 : O, Vp.v ϖ0 < 1 ∧ ∀ {ϖ : O}, Vp.v ϖ0 ≤ Vp.v ϖ → Vp.v (MaxByValuation.monomialValue C τ') ≤ Vp.v ϖ →
      ∀ s, WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) ∈ Ideal.span {ϖ} := by
  obtain ⟨ϖ0, hϖ0, h⟩ := hN
  refine ⟨ϖ0, hϖ0, fun {ϖ} h0 h1 s => ?_⟩
  have hs := h s
  rw [Ideal.mem_span_singleton'] at hs
  obtain ⟨c0, hc0⟩ := hs
  obtain ⟨c1, rfl⟩ := Ideal.Quotient.mk_surjective c0
  rw [← map_mul, RingHom.comp_apply, ← map_sub, Ideal.Quotient.eq] at hc0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hc0
  have e : j' s - j s = c1 * WittVector.teichmuller p ϖ0 - b * j' (C.definingEquation p) := by rw [hb]; ring
  rw [← map_sub, e, map_sub, map_mul, map_mul]
  refine Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
  · rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact MaxByValuation.mem_span_singleton_of_valuation_le Vp (Ideal.mem_span_singleton_self ϖ0) h0
  · exact MaxByValuation.mem_span_singleton_of_valuation_le Vp (MaxByValuation.constantCoeff_definingEquation_mem_span hj') h1

theorem constantCoeff_mul_sub_mem_span_of_mul_eq (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) {q : Ideal c.A} (hc : IsCenter P (localizationAt c.A q))
    (a : localizationAt c.A q) (a' b : c.A) (e : (a : K) * b = a') (x y : c.S)
    (hx : Ideal.Quotient.mk _ x = c.fch.ι a') (hy : Ideal.Quotient.mk _ y = c.fch.ι b) (w : WittVector p O)
    (hw : Ideal.Quotient.mk _ w = evalAtCenterRingHom hCy P hc a) {ϖ : O} (hle : Vp.v (MaxByValuation.monomialValue c.C τ) ≤ Vp.v ϖ) :
    WittVector.constantCoeff w * WittVector.constantCoeff (j y) - WittVector.constantCoeff (j x) ∈
      Ideal.span {ϖ} := by
  obtain ⟨hx₁, ex₁⟩ := hL.2.2 a' x hx
  obtain ⟨hy₁, ey₁⟩ := hL.2.2 b y hy
  have r := eval_mul_eval_of_mul_eq P (hc.1 a.2) hy₁ hx₁ e
  rw [← algebraMap_eq_eval_of_mem_support hCy P hc a (hc.1 a.2), ← ey₁, ← ex₁, ← hw, ← map_mul, ← map_mul] at r
  have r' := algebraMap_untiltRing_untiltField_injective hCy P r
  rw [Ideal.Quotient.eq] at r'
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 r'
  have hξ : P.ξ ∈ Ideal.span {j (c.C.definingEquation p)} := by rw [← span_untiltGenerator_eq_span_definingEquation hCy hL]; exact Ideal.mem_span_singleton_self _
  obtain ⟨d2, hd2⟩ := Ideal.mem_span_singleton'.1 hξ
  have e1 : w * j y - j x = d * (d2 * j (c.C.definingEquation p)) := by rw [hd2]; exact hd.symm
  have e2 := congrArg WittVector.constantCoeff e1
  simp only [map_sub, map_mul] at e2
  rw [e2]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (MaxByValuation.mem_span_singleton_of_valuation_le Vp (MaxByValuation.constantCoeff_definingEquation_mem_span hL.2.1) hle))

theorem isUnit_constantCoeff_of_notMem_openUnitBallIdeal (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {j : c.S →+* WittVector p O}
    (hd : IsDistinguished Vp (j (c.C.definingEquation p))) {b : c.A} {y : c.S} (hy : Ideal.Quotient.mk _ y = c.fch.ι b)
    (hb : b ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (residueOfChart Vp c j)) : IsUnit (WittVector.constantCoeff (j y)) := by
  rw [mem_openUnitBallIdeal_iff hCy c hd b y hy, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hd] at hb
  have hv : Vp.v (WittVector.constantCoeff (j y)) = 1 := le_antisymm (Vp.le_one _) (not_lt.1 hb)
  exact isUnit_of_dvd_one (Vp.dvd_of_le _ _ (le_of_eq (by rw [hv, Valuation.map_one])))

theorem nearAt_of_isNear (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P Q : UntiltPoint Vp Λ K t}
    {jP jQ : c.S →+* WittVector p O} {τP τQ : Fin c.n → O} (hChartLiftP : IsChartLift c (AlgHom.id Λ K) P jP τP)
    (hLQ : IsChartLift c (AlgHom.id Λ K) Q jQ τQ) (hN : IsNear Vp c.C jP jQ) (hdP : IsDistinguished Vp (jP (c.C.definingEquation p)))
    (hcP : IsCenter P (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (residueOfChart Vp c jP))))
    (hcQ : IsCenter Q (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (residueOfChart Vp c jP)))) :
    NearAt π (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (residueOfChart Vp c jP))) P Q := by
  set q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdP c.A (residueOfChart Vp c jP) with hq
  have hqp : q.IsPrime := inferInstance
  obtain ⟨ϖ0, hϖ0, hcc⟩ := constantCoeff_sub_mem_span_of_near hN hLQ.2.1
  set ϖ := MaxByValuation.maxByValuation Vp (MaxByValuation.maxByValuation Vp ϖ0 (MaxByValuation.monomialValue c.C τP)) (MaxByValuation.monomialValue c.C τQ) with hϖdef
  have hϖ : Vp.v ϖ < 1 := MaxByValuation.maxByValuation_lt_one Vp (MaxByValuation.maxByValuation_lt_one Vp hϖ0 hChartLiftP.2.1.2.2) hLQ.2.1.2.2
  have h0 : Vp.v ϖ0 ≤ Vp.v ϖ := (MaxByValuation.le_maxByValuation_left Vp _ _).trans (MaxByValuation.le_maxByValuation_left Vp _ _)
  have hP0 : Vp.v (MaxByValuation.monomialValue c.C τP) ≤ Vp.v ϖ :=
    (MaxByValuation.le_maxByValuation_right Vp _ _).trans (MaxByValuation.le_maxByValuation_left Vp _ _)
  have hQ0 : Vp.v (MaxByValuation.monomialValue c.C τQ) ≤ Vp.v ϖ := MaxByValuation.le_maxByValuation_right Vp _ _
  refine ⟨evalAtCenterRingHom hCy P hcP, evalAtCenterRingHom hCy Q hcQ, fun x h => algebraMap_eq_eval_of_mem_support hCy P hcP x h, fun x h => algebraMap_eq_eval_of_mem_support hCy Q hcQ x h,
    ϖ, hϖ, untiltRingNorm_le_of_monomialValue_le hCy hChartLiftP hqp hcP hP0, untiltRingNorm_le_of_monomialValue_le hCy hLQ hqp hcQ hQ0, ?_⟩
  intro a wP wQ hwP hwQ
  obtain ⟨a', b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt c.A q hqp (a : K) a.2
  obtain ⟨x, hx⟩ := exists_toQuotient_eq_mk c a'
  obtain ⟨y, hy⟩ := exists_toQuotient_eq_mk c b
  have A1 := constantCoeff_mul_sub_mem_span_of_mul_eq hCy hChartLiftP hcP a a' b e x y hx hy wP hwP hP0
  have A2 := constantCoeff_mul_sub_mem_span_of_mul_eq hCy hLQ hcQ a a' b e x y hx hy wQ hwQ hQ0
  have N1 := hcc h0 hQ0 x
  have N2 := hcc h0 hQ0 y
  obtain ⟨u, hu⟩ := isUnit_constantCoeff_of_notMem_openUnitBallIdeal hCy hdP hy hb
  have key : (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) * WittVector.constantCoeff (jP y) ∈
      Ideal.span {ϖ} := by
    have e4 : (WittVector.constantCoeff wP - WittVector.constantCoeff wQ) * WittVector.constantCoeff (jP y) =
        (WittVector.constantCoeff wP * WittVector.constantCoeff (jP y) - WittVector.constantCoeff (jP x)) -
        (WittVector.constantCoeff wQ * WittVector.constantCoeff (jQ y) - WittVector.constantCoeff (jQ x)) -
        (WittVector.constantCoeff (jQ x) - WittVector.constantCoeff (jP x)) +
        WittVector.constantCoeff wQ * (WittVector.constantCoeff (jQ y) - WittVector.constantCoeff (jP y)) := by ring
    rw [e4]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ A1 A2) N1) (Ideal.mul_mem_left _ _ N2)
  have e5 : WittVector.constantCoeff wP - WittVector.constantCoeff wQ =
      ((WittVector.constantCoeff wP - WittVector.constantCoeff wQ) * WittVector.constantCoeff (jP y)) *
        ((u⁻¹ : Oˣ) : O) := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [e5]
  exact Ideal.mul_mem_right _ _ key

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
