import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ChartRingNormLeOne
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem untiltFieldNorm_prod (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → UntiltField V ξ) : untiltFieldNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltFieldNorm V ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [untiltFieldNorm_one hC hN hξ]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, untiltFieldNorm_mul hC hξ, ih]

theorem mul_right_cancel_of_untiltFieldNorm_ne_zero (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (y w z : UntiltField V ξ) (hz : untiltFieldNorm V ξ z ≠ 0)
    (h : y * z = w * z) : y = w := by
  have h1 : (y - w) * z = 0 := by rw [sub_mul, h, sub_self]
  have h2 := congrArg (untiltFieldNorm V ξ) h1
  rw [untiltFieldNorm_mul hC hξ, untiltFieldNorm_zero hC hξ] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp ((norm_eq_zero_iff hC hξ _).mp h3)
  · exact absurd h3 hz
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem isDistinguished_map_distinguishedPowerSeries (S : PolydiscData V F₀ N X' P) (ε : Fin S.c.n → O)
    (ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hq : IsOpenUnitBallPoint V ε ψ) :
    IsDistinguished V (ψ (distinguishedPowerSeries S.tiltUniformizer S.h)) := by
  have h1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ (isLift S) S.isFormalExpansionMap hq).1
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V S.c.n S.c.S S.c.C _ S.τ h1
  have h3 : (ψ.toRingHom.comp S.J) (S.c.C.definingEquation p) = ψ (distinguishedPowerSeries S.tiltUniformizer S.h) := by
    simp [S.phi, PolydiscData.tiltUniformizer]
  rwa [h3] at h2

noncomputable def uniformizerPowMulVarProdPow (S : PolydiscData V F₀ N X' P) (M D : ℕ) : O := S.tiltUniformizer ^ M * (∏ j, S.vb j) ^ D

theorem v_uniformizerPowMulVarProdPow_ne_zero (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (M D : ℕ) :
    V.v (uniformizerPowMulVarProdPow S M D) ≠ 0 := by
  rw [uniformizerPowMulVarProdPow, map_mul, map_pow, map_pow, map_prod]
  refine mul_ne_zero (pow_ne_zero _ fun h => tiltUniformizer_ne_zero S (V.eq_zero _ h)) (pow_ne_zero _ ?_)
  exact Finset.prod_ne_zero_iff.mpr fun j _ => v_varTilt_ne_zero hC hN S j

theorem eval_evalPolynomial_eq (S : PolydiscData V F₀ N X' P) {ξ : WittVector p O} (e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ)
    (a : K') (hL : a ∈ laurentSubalgebra (k := k) S.c X'.v) (B : MvPolynomial (Fin l) S.c.A) (M D : ℕ)
    (hB : a * toExtensionField S.c (boundaryMonomial S.c) ^ M * (∏ i, X'.v i) ^ D = evalPolynomial S.c X'.v B) :
    e ⟨evalPolynomial S.c X'.v B, evalPolynomial_mem_laurentSubalgebra S.c X'.v B⟩ = e ⟨a, hL⟩ * e ⟨_, toExtensionField_mem_laurentSubalgebra S.c X'.v (boundaryMonomial S.c)⟩ ^ M *
      (∏ j, e ⟨X'.v j, var_mem_laurentSubalgebra S.c X'.v j⟩) ^ D := by
  have : (⟨evalPolynomial S.c X'.v B, evalPolynomial_mem_laurentSubalgebra S.c X'.v B⟩ : laurentSubalgebra (k := k) S.c X'.v) =
      ⟨a, hL⟩ * ⟨_, toExtensionField_mem_laurentSubalgebra S.c X'.v (boundaryMonomial S.c)⟩ ^ M * (∏ j, ⟨X'.v j, var_mem_laurentSubalgebra S.c X'.v j⟩) ^ D := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
    exact hB.symm
  rw [this, map_mul, map_mul, map_pow, map_pow, map_prod]

theorem untiltNorm_evalLaurent_le (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X)
    (hR : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    (hEv : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
      q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
        ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (a : K') (ha : a ∈ S.chartRing) (B : MvPolynomial (Fin l) S.c.A) (M D : ℕ)
    (hB : a * toExtensionField S.c (boundaryMonomial S.c) ^ M * (∏ i, X'.v i) ^ D = evalPolynomial S.c X'.v B)
    (q : PolydiscPoint p O S.c.n l) (hq : IsOpenUnitBallPoint V q.1 q.2.1) :
    untiltNorm V (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)) (evalLaurent (laurentOfPolynomial S.c S.J S.vb B) q) ≤ V.v (uniformizerPowMulVarProdPow S M D) := by
  have hξ := isDistinguished_map_distinguishedPowerSeries S q.1 q.2.1 hq
  obtain ⟨e, he⟩ := hEv q hq _ hξ (Ideal.subset_span rfl)
  have h1 := eval_evalPolynomial_eq_evalLaurent S.c S.J S.vb X'.v q _ e he B
  rw [eval_evalPolynomial_eq S e a (hR ha) B M D hB] at h1
  have h2 := congrArg (untiltFieldNorm V _) h1
  rw [untiltFieldNorm_algebraMap_mk hC hξ, untiltFieldNorm_mul hC hξ, untiltFieldNorm_mul hC hξ, untiltFieldNorm_pow hC hN hξ, untiltFieldNorm_pow hC hN hξ, untiltFieldNorm_prod hC hN hξ,
    untiltFieldNorm_boundaryMonomial_of_isEvalAt hC hN S hξ he] at h2
  simp only [untiltFieldNorm_var_of_isEvalAt hC hN S hξ he] at h2
  rw [← h2, uniformizerPowMulVarProdPow, map_mul, map_pow, map_pow, map_prod]
  have h3 := untiltFieldNorm_chartRing_le_one hC hN S hP hR hξ he a ha
  calc untiltFieldNorm V _ (e ⟨a, hR ha⟩) * V.v S.tiltUniformizer ^ M * (∏ j, V.v (S.vb j)) ^ D
      ≤ 1 * V.v S.tiltUniformizer ^ M * (∏ j, V.v (S.vb j)) ^ D := by gcongr
    _ = V.v S.tiltUniformizer ^ M * (∏ j, V.v (S.vb j)) ^ D := by rw [one_mul]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
