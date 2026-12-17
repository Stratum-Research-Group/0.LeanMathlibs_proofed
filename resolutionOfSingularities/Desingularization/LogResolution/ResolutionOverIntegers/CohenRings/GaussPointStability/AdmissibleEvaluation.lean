import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CompletedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.KunzRegularityLogCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SpecMembership
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

theorem mem_of_forall_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) {x : K}
    (hx : ∀ R ∈ spec A, x ∈ R) : x ∈ A := by
  classical
  let I : Ideal A :=
    { carrier := {a | (a : K) * x ∈ A}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul] at *
        exact A.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at *
        exact A.mul_mem c.2 ha }
  by_contra hxA
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    have h2 : ((1 : A) : K) * x ∈ A := h1
    rw [OneMemClass.coe_one, one_mul] at h2
    exact hxA h2
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.mem_localizationAt hM.isPrime).1 (hx _ ⟨M, hM.isPrime, rfl⟩)
  apply hb
  apply hIM
  show (b : K) * x ∈ A
  rw [hab, mul_div_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.coe_ne_zero_of_not_mem hb)]
  exact a.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SpecMembership

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem evaluationAdmissible (k : Type u) [CommRing k] : EvalParameterNormLtOne k := by
  intro K K' _ _ _ _ _ _ p _ O _ _ _ V m t F₀ N l X' P S q hq ξ hξ hΦ e he i
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hsc : ∀ R ∈ spec S.c.A,
      algebraMap k K (t i) ∈ spanIn R {((∏ j, S.c.xA j ^ S.c.C.α j : S.c.A) : K)} := by
    intro R hR
    rw [← S.c.pi R hR]
    exact F₀.algebraMap_mem_boundaryIdeal R (S.c.sub hR) i
  by_cases hX : ((∏ j, S.c.xA j ^ S.c.C.α j : S.c.A) : K) = 0
  · have h0 : algebraMap k K (t i) = 0 := by
      have hR : localizationAt S.c.A ⊥ ∈ spec S.c.A := ⟨⊥, Ideal.isPrime_bot, rfl⟩
      have h := hsc _ hR
      rw [hX] at h
      have h' : algebraMap k K (t i) ∈ Submodule.span (localizationAt S.c.A ⊥) {(0 : K)} := h
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h'
      exact h'
    have h1 : algebraMap k (laurentSubalgebra (k := k) S.c X'.v) (t i) = 0 := by
      apply Subtype.ext
      show algebraMap k K' (t i) = 0
      rw [IsScalarTower.algebraMap_apply k K K', h0, map_zero]
    rw [h1, map_zero, (UntiltFieldNorm.untiltFieldNorm_eq_zero_iff V ξ hN hξ 0).2 rfl]
    exact zero_lt_one
  · have hmem : algebraMap k K (t i) / ((∏ j, S.c.xA j ^ S.c.C.α j : S.c.A) : K) ∈ S.c.A := by
      apply SpecMembership.mem_of_forall_mem_spec
      intro R hR
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsc R hR)
      rw [Subalgebra.smul_def] at hr
      rw [← hr, smul_eq_mul, mul_div_cancel_right₀ _ hX]
      exact r.2
    let a : S.c.A := ⟨_, hmem⟩
    have hL1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toExtensionField_mem_laurentSubalgebra S.c X'.v (boundaryMonomial S.c)
    have hL2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toExtensionField_mem_laurentSubalgebra S.c X'.v a
    have hsplit : algebraMap k (laurentSubalgebra (k := k) S.c X'.v) (t i) = ⟨_, hL1⟩ * ⟨_, hL2⟩ := by
      apply Subtype.ext
      show algebraMap k K' (t i) = toExtensionField S.c (boundaryMonomial S.c) * toExtensionField S.c a
      rw [IsScalarTower.algebraMap_apply k K K']
      unfold toExtensionField
      rw [← map_mul]
      congr 1
      show algebraMap k K (t i) = ((∏ j, S.c.xA j ^ S.c.C.α j : S.c.A) : K) *
        (algebraMap k K (t i) / ((∏ j, S.c.xA j ^ S.c.C.α j : S.c.A) : K))
      rw [mul_div_cancel₀ _ hX]
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι a)
    have hxαι : Ideal.Quotient.mk (Ideal.span {S.c.C.definingEquation p}) S.c.C.monomial = S.c.fch.ι (boundaryMonomial S.c) := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, boundaryMonomial, map_prod, map_pow, S.c.hx]
    rw [hsplit, map_mul, UntiltFieldNorm.untiltFieldNorm_mul V ξ hN hξ, he.1 (boundaryMonomial S.c) S.c.C.monomial hxαι hL1, he.1 a sa hsa hL2,
      UntiltFieldNorm.untiltFieldNorm_algebraMap V ξ hN hξ, UntiltFieldNorm.untiltFieldNorm_algebraMap V ξ hN hξ, UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.formalExpansion_monomial_eq S, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    obtain ⟨htm, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
    rw [hmul, htm]
    calc V.v S.tiltUniformizer * untiltNorm V ξ (q.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.monomialUnitFactor S)) *
          untiltRingNorm V ξ (Ideal.Quotient.mk _ (q.2.1 (S.J sa))) ≤ V.v S.tiltUniformizer * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl (hle1 _)) (UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ _)
      _ < 1 := by rw [mul_one, mul_one]; exact S.lift.2.1.2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
