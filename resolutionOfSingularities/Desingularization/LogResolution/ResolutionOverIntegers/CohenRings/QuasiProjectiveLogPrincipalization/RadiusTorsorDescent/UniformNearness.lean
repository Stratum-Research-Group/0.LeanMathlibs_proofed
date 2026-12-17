import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UniformNearnessOfLocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

namespace TeichmullerCongruence

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

lemma constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
  WittVector.teichmuller_coeff_zero p c

lemma constantCoeff_mem_span_of_norm_le (P : UntiltPoint Vp Λ K tt) (w : WittVector p O) (ϖ : O)
    (hξ : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ})
    (h : untiltRingNorm Vp P.ξ (Ideal.Quotient.mk _ w) ≤ Vp.v ϖ) : WittVector.constantCoeff w ∈ Ideal.span {ϖ} := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hC := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P.ξ P.dist
  rw [hC.1] at h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (((hN P.ξ P.dist).2.2.2.1 w ϖ).1 h)
  rw [← hab, map_add, map_mul, map_mul, constantCoeff_teichmuller]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ϖ)) (Ideal.mul_mem_left _ _ hξ)

lemma congAt_of_norm_sub_teichmuller_le {P Q : UntiltPoint Vp Λ K tt} {f : K} (hP : f ∈ P.R) (hQ : f ∈ Q.R) (c ϖ : O)
    (hξP : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ}) (hξQ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ})
    (hbP : untiltFieldNorm Vp P.ξ (P.η ⟨f, hP⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) ≤ Vp.v ϖ)
    (hbQ : untiltFieldNorm Vp Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) ≤ Vp.v ϖ) :
    UnitBallCongruence.IsCongruentModAt ϖ P Q f := by
  refine ⟨hP, hQ, fun wP wQ hwP hwQ => ?_⟩
  have eP : P.η ⟨f, hP⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) =
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (wP - WittVector.teichmuller p c)) := by
    rw [← hwP, map_sub, map_sub]
  have eQ : Q.η ⟨f, hQ⟩ - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) =
      algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (wQ - WittVector.teichmuller p c)) := by
    rw [← hwQ, map_sub, map_sub]
  rw [eP, ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P.ξ P.dist).2.2.2.2.2.1] at hbP
  rw [eQ, ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q.ξ Q.dist).2.2.2.2.2.1] at hbQ
  have aP := constantCoeff_mem_span_of_norm_le P _ ϖ hξP hbP
  have aQ := constantCoeff_mem_span_of_norm_le Q _ ϖ hξQ hbQ
  rw [map_sub, constantCoeff_teichmuller] at aP aQ
  have e : WittVector.constantCoeff wP - WittVector.constantCoeff wQ =
      (WittVector.constantCoeff wP - c) - (WittVector.constantCoeff wQ - c) := by ring
  rw [e]; exact sub_mem aP aQ

lemma exists_lt_one_forall_mem_finset {ι : Type u} (S : Finset ι) (Good : ι → NNReal → Prop)
    (hmono : ∀ i r r', r ≤ r' → Good i r → Good i r') (h : ∀ i ∈ S, ∃ r : NNReal, r < 1 ∧ Good i r) :
    ∃ r : NNReal, r < 1 ∧ ∀ i ∈ S, Good i r := by
  classical
  revert h
  refine Finset.induction_on S (fun _ => ⟨0, zero_lt_one, fun i hi => absurd hi (Finset.notMem_empty i)⟩) ?_
  intro a S _ ih h
  obtain ⟨r, hr, hS⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
  obtain ⟨ra, hra, hA⟩ := h a (Finset.mem_insert_self a S)
  refine ⟨max r ra, max_lt hr hra, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact hmono _ _ _ (le_max_right _ _) hA
  · exact hmono _ _ _ (le_max_left _ _) (hS i hi)

lemma v_nonneg (X : UntiltPoint Vp Λ K tt) {f : K} (h : f ∈ X.R) : 0 ≤ X.seminorm f := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X h]; exact NNReal.coe_nonneg _

lemma v_mul (X : UntiltPoint Vp Λ K tt) {f g : K} (hf : f ∈ X.R) (hg : g ∈ X.R) : X.seminorm (f * g) = X.seminorm f * X.seminorm g := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X hf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X hg, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X (X.R.mul_mem hf hg)]
  have e : (⟨f * g, X.R.mul_mem hf hg⟩ : X.R) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
  rw [e, map_mul, ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) X.ξ X.dist).2.2.1]; push_cast; rfl

lemma v_add_le_max (X : UntiltPoint Vp Λ K tt) {f g : K} (hf : f ∈ X.R) (hg : g ∈ X.R) : X.seminorm (f + g) ≤ max (X.seminorm f) (X.seminorm g) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X hf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X hg, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X (X.R.add_mem hf hg)]
  have e : (⟨f + g, X.R.add_mem hf hg⟩ : X.R) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  rw [e, map_add, ← NNReal.coe_max]
  exact_mod_cast ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) X.ξ X.dist).2.2.2.1 _ _

lemma v_zero (X : UntiltPoint Vp Λ K tt) : X.seminorm 0 = 0 := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.seminorm_eq_untiltFieldNorm X X.R.zero_mem]
  have e : (⟨0, X.R.zero_mem⟩ : X.R) = 0 := rfl
  rw [e, map_zero, (((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) X.ξ X.dist).2.2.2.2.1 0).2 rfl]; rfl

lemma v_le_of_mem_spanIn (X : UntiltPoint Vp Λ K tt) {R' : Subalgebra Λ K} (hc : IsCenter X R') {T : Set K} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ t ∈ T, t ∈ R' ∧ X.seminorm t ≤ ρ) : ∀ x ∈ spanIn R' T, X.seminorm x ≤ ρ := by
  intro x hx
  have key : x ∈ R' ∧ X.seminorm x ≤ ρ := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hT x hx
    | zero => exact ⟨R'.zero_mem, by rw [v_zero]; exact hρ⟩
    | add x y _ _ hx hy =>
      exact ⟨R'.add_mem hx.1 hy.1, le_trans (v_add_le_max X (hc.1 hx.1) (hc.1 hy.1)) (max_le hx.2 hy.2)⟩
    | smul a x _ hx =>
      have e : a • x = (a : K) * x := rfl
      rw [e]
      refine ⟨R'.mul_mem a.2 hx.1, ?_⟩
      rw [v_mul X (hc.1 a.2) (hc.1 hx.1)]
      calc X.seminorm a * X.seminorm x ≤ 1 * ρ :=
            mul_le_mul (hc.2 a a.2).1 hx.2 (v_nonneg X (hc.1 hx.1)) zero_le_one
        _ = ρ := one_mul ρ
  exact key.2

theorem forall_congAt_of_congAt_generators {P Q : UntiltPoint Vp Λ K tt} {B₁ : Set K} {R' : Subalgebra Λ K} {ϖ : O}
    (hξP : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ}) (hξQ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ})
    (hc : IsCenter P R') (hcQ : IsCenter Q R')
    (hA : ∀ f ∈ B₁, f ∈ UnitBallCongruence.unitBall P ⊓ UnitBallCongruence.unitBall Q) (hΛ : ∀ r : Λ, algebraMap Λ K r ∈ B₁)
    (hC : ∀ f ∈ B₁, UnitBallCongruence.IsCongruentModAt ϖ P Q f)
    (hF : ∀ f ∈ R', ∃ s ∈ Algebra.adjoin Λ B₁, ∃ t ∈ Algebra.adjoin Λ B₁, IsUnitIn R' t ∧ f = s / t) :
    ∀ f ∈ R', UnitBallCongruence.IsCongruentModAt ϖ P Q f := by
  let A : Subalgebra Λ K := UnitBallCongruence.unitBall P ⊓ UnitBallCongruence.unitBall Q
  have hAP : A ≤ P.R := fun x hx => hx.1.1
  have hAQ : A ≤ Q.R := fun x hx => hx.2.1
  have hbP : ∀ f ∈ A, P.seminorm f ≤ 1 := fun f hf => UnitBallCongruence.seminorm_le_one_of_mem_unitBall hf.1
  have hbQ : ∀ f ∈ A, Q.seminorm f ≤ 1 := fun f hf => UnitBallCongruence.seminorm_le_one_of_mem_unitBall hf.2
  let φ : A →+* O ⧸ Ideal.span {ϖ} := (UnitBallCongruence.reductionModUniformizer P.ξ ϖ hξP).comp (UnitBallCongruence.evalUntiltRing P A hAP hbP)
  let ψ : A →+* O ⧸ Ideal.span {ϖ} := (UnitBallCongruence.reductionModUniformizer Q.ξ ϖ hξQ).comp (UnitBallCongruence.evalUntiltRing Q A hAQ hbQ)
  have hR'A : R' ≤ A := fun f hf =>
    ⟨UnitBallCongruence.mem_unitBall (hc.1 hf) (hc.2 f hf).1, UnitBallCongruence.mem_unitBall (hcQ.1 hf) (hcQ.2 f hf).1⟩
  have hgen : ∀ x (hx : x ∈ A), UnitBallCongruence.IsCongruentModAt ϖ P Q x → φ ⟨x, hx⟩ = ψ ⟨x, hx⟩ := by
    intro x hx ⟨hP, hQ, h⟩
    obtain ⟨wP, hwP⟩ := Ideal.Quotient.mk_surjective (UnitBallCongruence.evalUntiltRing P A hAP hbP ⟨x, hx⟩)
    obtain ⟨wQ, hwQ⟩ := Ideal.Quotient.mk_surjective (UnitBallCongruence.evalUntiltRing Q A hAQ hbQ ⟨x, hx⟩)
    have := h wP wQ (by rw [hwP]; exact UnitBallCongruence.algebraMap_evalUntiltRing P A hAP hbP ⟨x, hx⟩ hP)
      (by rw [hwQ]; exact UnitBallCongruence.algebraMap_evalUntiltRing Q A hAQ hbQ ⟨x, hx⟩ hQ)
    show UnitBallCongruence.reductionModUniformizer P.ξ ϖ hξP _ = UnitBallCongruence.reductionModUniformizer Q.ξ ϖ hξQ _
    rw [← hwP, ← hwQ, UnitBallCongruence.reductionModUniformizer_mk, UnitBallCongruence.reductionModUniformizer_mk]
    exact Ideal.Quotient.eq.2 this
  have hGen : ∀ s ∈ Algebra.adjoin Λ B₁, ∃ hs : s ∈ A, φ ⟨s, hs⟩ = ψ ⟨s, hs⟩ := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => exact ⟨hA x hx, hgen x _ (hC x hx)⟩
    | algebraMap r => exact ⟨hA _ (hΛ r), hgen _ _ (hC _ (hΛ r))⟩
    | add x y _ _ hx hy =>
      obtain ⟨hxA, ex⟩ := hx; obtain ⟨hyA, ey⟩ := hy
      refine ⟨A.add_mem hxA hyA, ?_⟩
      have e : (⟨x + y, A.add_mem hxA hyA⟩ : A) = ⟨x, hxA⟩ + ⟨y, hyA⟩ := rfl
      rw [e, map_add, map_add, ex, ey]
    | mul x y _ _ hx hy =>
      obtain ⟨hxA, ex⟩ := hx; obtain ⟨hyA, ey⟩ := hy
      refine ⟨A.mul_mem hxA hyA, ?_⟩
      have e : (⟨x * y, A.mul_mem hxA hyA⟩ : A) = ⟨x, hxA⟩ * ⟨y, hyA⟩ := rfl
      rw [e, map_mul, map_mul, ex, ey]
  have hEq : ∀ f (hf : f ∈ R'), φ ⟨f, hR'A hf⟩ = ψ ⟨f, hR'A hf⟩ := by
    intro f hf
    obtain ⟨s, hs, t, ht, htU, rfl⟩ := hF f hf
    obtain ⟨hsA, es⟩ := hGen s hs
    obtain ⟨htA, et⟩ := hGen t ht
    have hiA : t⁻¹ ∈ A := hR'A htU.2.2
    have e1 : (⟨t, htA⟩ : A) * ⟨t⁻¹, hiA⟩ = 1 := Subtype.ext (mul_inv_cancel₀ htU.2.1)
    have ei : φ ⟨t⁻¹, hiA⟩ = ψ ⟨t⁻¹, hiA⟩ := by
      have a1 := congrArg φ e1; have a2 := congrArg ψ e1
      rw [map_mul, map_one] at a1 a2
      calc φ ⟨t⁻¹, hiA⟩ = φ ⟨t⁻¹, hiA⟩ * (ψ ⟨t, htA⟩ * ψ ⟨t⁻¹, hiA⟩) := by rw [a2, mul_one]
        _ = (φ ⟨t, htA⟩ * φ ⟨t⁻¹, hiA⟩) * ψ ⟨t⁻¹, hiA⟩ := by rw [← et]; ring
        _ = ψ ⟨t⁻¹, hiA⟩ := by rw [a1, one_mul]
    have e2 : (⟨s / t, hR'A hf⟩ : A) = ⟨s, hsA⟩ * ⟨t⁻¹, hiA⟩ := Subtype.ext (div_eq_mul_inv s t)
    rw [e2, map_mul, map_mul, es, ei]
  intro f hf
  refine ⟨hc.1 hf, hcQ.1 hf, fun wP wQ hwP hwQ => ?_⟩
  have eP : Ideal.Quotient.mk _ wP = UnitBallCongruence.evalUntiltRing P A hAP hbP ⟨f, hR'A hf⟩ :=
    UnitBallCongruence.algebraMap_untiltRing_injective P (by rw [hwP, UnitBallCongruence.algebraMap_evalUntiltRing P A hAP hbP ⟨f, hR'A hf⟩ (hc.1 hf)])
  have eQ : Ideal.Quotient.mk _ wQ = UnitBallCongruence.evalUntiltRing Q A hAQ hbQ ⟨f, hR'A hf⟩ :=
    UnitBallCongruence.algebraMap_untiltRing_injective Q (by rw [hwQ, UnitBallCongruence.algebraMap_evalUntiltRing Q A hAQ hbQ ⟨f, hR'A hf⟩ (hcQ.1 hf)])
  have := hEq f hf
  change UnitBallCongruence.reductionModUniformizer P.ξ ϖ hξP (UnitBallCongruence.evalUntiltRing P A hAP hbP ⟨f, hR'A hf⟩) =
    UnitBallCongruence.reductionModUniformizer Q.ξ ϖ hξQ (UnitBallCongruence.evalUntiltRing Q A hAQ hbQ ⟨f, hR'A hf⟩) at this
  rw [← eP, ← eQ, UnitBallCongruence.reductionModUniformizer_mk, UnitBallCongruence.reductionModUniformizer_mk] at this
  exact Ideal.Quotient.eq.1 this

end
end TeichmullerCongruence

section
variable {Λ : Type u} [CommRing Λ] {mm : ℕ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem uniformNearness (Vp : PerfectCompleteValuation p O) (tt : Fin mm → Λ) (K : Type u) [Field K] [Algebra Λ K] : UniformNearnessOfLocalToricForm Vp tt K := by
  intro hAC P Q B₀ R' G π' hB hG hc hL ⟨ϖ₁, hϖ₁, hC₁⟩ ⟨S, hSsub, hFin⟩ ⟨T, hT, hπT⟩
  have hcQ : IsCenter Q R' := (sameGeometricCenter_and_haveCommonNonzeroTilt_of_isLocalToricForm hAC hB hG hc hL).1.2.1
  obtain ⟨hξP₁, hξQ₁⟩ := UnitBallCongruence.constantCoeff_mem_span_of_isCongruentModAt_zero (hC₁ 0 B₀.zero_mem)
  obtain ⟨rS, hrS, hS⟩ := TeichmullerCongruence.exists_lt_one_forall_mem_finset S
    (fun s r => ∃ (hP : s ∈ P.R) (hQ : s ∈ Q.R) (c : O),
      untiltFieldNorm Vp P.ξ (P.η ⟨s, hP⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
        (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) ≤ r ∧
      untiltFieldNorm Vp Q.ξ (Q.η ⟨s, hQ⟩ - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)
        (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) ≤ r)
    (fun _ _ _ hr ⟨hP, hQ, c, h1, h2⟩ => ⟨hP, hQ, c, h1.trans hr, h2.trans hr⟩)
    (fun s hs => by
      have hs' := hSsub hs
      obtain ⟨b, -, ⟨hP, h1⟩, ⟨hQ, h2⟩⟩ := haveCommonNonzeroTilt_of_mem_laurentMonomials hG hs'.1 ((hc.2 s hs'.2).1)
      have h1' := NNReal.coe_lt_coe.1 h1
      have h2' := NNReal.coe_lt_coe.1 h2
      exact ⟨max _ _, max_lt (h1'.trans_le (Vp.le_one b)) (h2'.trans_le (Vp.le_one b)), hP, hQ, b,
        le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨rT, hrT, hTb⟩ := TeichmullerCongruence.exists_lt_one_forall_mem_finset T (fun t r => P.seminorm t ≤ r ∧ Q.seminorm t ≤ r)
    (fun _ _ _ hr ⟨h1, h2⟩ => ⟨h1.trans (NNReal.coe_le_coe.2 hr), h2.trans (NNReal.coe_le_coe.2 hr)⟩)
    (fun t ht => by
      obtain ⟨htR, hPt⟩ := hT t ht
      have hnu : ¬ IsUnitIn R' t := ((hc.2 t htR).2).1 hPt
      have hQt : Q.seminorm t < 1 := ((hcQ.2 t htR).2).2 hnu
      refine ⟨(max (P.seminorm t) (Q.seminorm t)).toNNReal, Real.toNNReal_lt_one.2 (max_lt hPt hQt), ?_, ?_⟩
      · exact (le_max_left _ _).trans (Real.le_coe_toNNReal _)
      · exact (le_max_right _ _).trans (Real.le_coe_toNNReal _))
  have hr1 : max (max rS rT) (max (Vp.v ϖ₁) (1 / 2)) < 1 :=
    max_lt (max_lt hrS hrT) (max_lt hϖ₁ (by norm_num))
  have hr0 : 0 < max (max rS rT) (max (Vp.v ϖ₁) (1 / 2)) :=
    lt_of_lt_of_le (by norm_num : (0 : NNReal) < 1 / 2) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val _ hr0 hr1.le
  have hsub : Ideal.span {ϖ₁} ≤ Ideal.span {ϖ} :=
    Ideal.span_singleton_le_span_singleton.2
      (Vp.dvd_of_le ϖ₁ ϖ (by rw [hϖ]; exact (le_max_left _ _).trans (le_max_right _ _)))
  have hξP := hsub hξP₁
  have hξQ := hsub hξQ₁
  have hC₀ : ∀ f ∈ B₀, UnitBallCongruence.IsCongruentModAt ϖ P Q f := fun f hf => by
    obtain ⟨h1, h2, h⟩ := hC₁ f hf
    exact ⟨h1, h2, fun wP wQ a b => hsub (h wP wQ a b)⟩
  have hCS : ∀ s ∈ S, UnitBallCongruence.IsCongruentModAt ϖ P Q s := fun s hs => by
    obtain ⟨hP, hQ, c, h1, h2⟩ := hS s hs
    have hle : rS ≤ Vp.v ϖ := by rw [hϖ]; exact (le_max_left _ _).trans (le_max_left _ _)
    exact TeichmullerCongruence.congAt_of_norm_sub_teichmuller_le hP hQ c ϖ hξP hξQ (h1.trans hle) (h2.trans hle)
  have hR := TeichmullerCongruence.forall_congAt_of_congAt_generators (B₁ := (B₀ : Set K) ∪ ↑S) hξP hξQ hc hcQ
    (fun f hf => by
      rcases hf with hf | hf
      · obtain ⟨hQf, hQ1⟩ := exists_mem_support_norm_eval_le_one (hB f hf)
        obtain ⟨hPf, -, hP1, -⟩ := hB f hf
        exact ⟨⟨hPf, hP1⟩, hQf, by exact_mod_cast hQ1⟩
      · have hfR := (hSsub hf).2
        exact ⟨UnitBallCongruence.mem_unitBall (hc.1 hfR) (hc.2 f hfR).1, UnitBallCongruence.mem_unitBall (hcQ.1 hfR) (hcQ.2 f hfR).1⟩)
    (fun r => Or.inl (B₀.algebraMap_mem r))
    (fun f hf => by
      rcases hf with hf | hf
      · exact hC₀ f hf
      · exact hCS f hf)
    hFin
  refine ⟨ϖ, by rw [hϖ]; exact hr1, fun x hx => ?_, ?_⟩
  · have hle : (rT : ℝ) ≤ Vp.v ϖ := by
      rw [hϖ]; exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨(TeichmullerCongruence.v_le_of_mem_spanIn P hc (NNReal.coe_nonneg rT) (fun t ht => ⟨(hT t ht).1, (hTb t ht).1⟩) x (hπT hx)).trans hle,
      (TeichmullerCongruence.v_le_of_mem_spanIn Q hcQ (NNReal.coe_nonneg rT) (fun t ht => ⟨(hT t ht).1, (hTb t ht).2⟩) x (hπT hx)).trans hle⟩
  · rintro f (hf | ⟨-, hf⟩)
    · exact hC₀ f hf
    · exact hR f hf

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
