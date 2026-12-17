import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation (castExponents castExponents_apply castExponents_injective inv_mul_sq)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k} {P : UntiltPoint V k K' t}

theorem untiltFieldNorm_coordinate_of_isEvalAt (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) {q : PolydiscPoint p O S.c.n l}
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ}
    (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) (i : Fin S.c.n) (hi : i ∈ S.c.C.xs) :
    untiltFieldNorm V ξ (e ⟨toExtensionField S.c (S.c.xA i), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩) = V.v (S.τ i) := by
  rw [he.1 _ (S.c.C.coord i) (S.c.hx i).symm (toExtensionField_mem_laurentSubalgebra S.c X'.v _), untiltFieldNorm_algebraMap_mk hC hξ, untiltNorm_map_formalExpansion_coord hN hξ S q.2.1 i hi]

theorem untiltFieldNorm_boundaryMonomial_of_isEvalAt (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) {q : PolydiscPoint p O S.c.n l}
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ}
    (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) :
    untiltFieldNorm V ξ (e ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩) = V.v S.tiltUniformizer := by
  rw [he.1 _ S.c.C.monomial (toQuotient_boundaryMonomial S.c).symm (toExtensionField_mem_laurentSubalgebra S.c X'.v _), untiltFieldNorm_algebraMap_mk hC hξ, untiltNorm_map_formalExpansion_monomial hN hξ S q.2.1]

theorem untiltFieldNorm_var_of_isEvalAt (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) {q : PolydiscPoint p O S.c.n l}
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ}
    (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) (j : Fin l) :
    untiltFieldNorm V ξ (e ⟨X'.v j, var_mem_laurentSubalgebra S.c X'.v j⟩) = V.v (S.vb j) := by
  rw [he.2 j (var_mem_laurentSubalgebra S.c X'.v j), untiltFieldNorm_algebraMap_mk hC hξ, (hN ξ hξ).1, map_mul, v_coe_unit, mul_one]

theorem exists_untiltFieldNorm_eval_coordinate (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) (hi : i ∈ S.c.C.xs) :
    ∃ h : toExtensionField (K' := K') S.c (S.c.xA i) ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) = V.v (S.τ i) := by
  obtain ⟨h, hη⟩ := S.lift.2.2 (S.c.xA i) (S.c.C.coord i) (S.c.hx i).symm
  refine ⟨h, ?_⟩
  have e1 : P.η ⟨toExtensionField (K' := K') S.c (S.c.xA i), h⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (S.j (S.c.C.coord i))) := hη.symm
  rw [e1, untiltFieldNorm_algebraMap_mk hC P.dist, (isUnit_coordinateLiftUnit_and_liftHom_coord_eq S i hi).2, untiltNorm_teichmuller_mul_unit hN P.dist _ _ (isUnit_coordinateLiftUnit S i)]

theorem exists_untiltFieldNorm_eval_boundaryMonomial (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) :
    ∃ h : toExtensionField (K' := K') S.c (boundaryMonomial S.c) ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) = V.v S.tiltUniformizer := by
  obtain ⟨h, hη⟩ := S.lift.2.2 (boundaryMonomial S.c) S.c.C.monomial (toQuotient_boundaryMonomial S.c).symm
  refine ⟨h, ?_⟩
  have e1 : P.η ⟨toExtensionField (K' := K') S.c (boundaryMonomial S.c), h⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (S.j S.c.C.monomial)) := hη.symm
  rw [e1, untiltFieldNorm_algebraMap_mk hC P.dist, liftHom_monomial_eq, untiltNorm_teichmuller_mul_unit hN P.dist _ _ ((isUnit_monomialUnitFactor S).map _)]

theorem exists_untiltFieldNorm_eval_var (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (j : Fin l) :
    ∃ h : X'.v j ∈ P.R, untiltFieldNorm V P.ξ (P.η ⟨_, h⟩) = V.v (S.vb j) := by
  obtain ⟨h, hη⟩ := S.tilt j
  exact ⟨h, by rw [hη, untiltFieldNorm_algebraMap_mk hC P.dist, (hN P.ξ P.dist).1]⟩

theorem v_varTilt_ne_zero (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (j : Fin l) : V.v (S.vb j) ≠ 0 := by
  obtain ⟨h, hn⟩ := exists_untiltFieldNorm_eval_var hC hN S j
  have := S.vne j
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm at this
  rw [dif_pos h, hn] at this
  exact fun h0 => this (by rw [h0]; rfl)

theorem ne_zero_of_untiltFieldNorm_ne_zero (hC : UntiltFieldIsValued V) {x : K'} (h : x ∈ P.R) (hn : untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) ≠ 0) : x ≠ 0 := by
  rintro rfl
  apply hn
  have : (⟨0, h⟩ : P.R) = 0 := rfl
  rw [this, map_zero, untiltFieldNorm_zero hC P.dist]

theorem inv_mem_support_of_untiltFieldNorm_ne_zero (hC : UntiltFieldIsValued V) {x : K'} (h : x ∈ P.R) (hn : untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) ≠ 0) : x⁻¹ ∈ P.R := by
  have h1 : P.η ⟨x, h⟩ ≠ 0 := by
    intro h0; apply hn; rw [h0, untiltFieldNorm_zero hC P.dist]
  have h2 : IsUnitIn P.R x := by
    by_contra h3
    exact h1 ((P.ker ⟨x, h⟩).2 h3)
  exact h2.2.2

theorem toExtensionField_boundaryMonomial_ne_zero (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) :
    toExtensionField (K' := K') S.c (boundaryMonomial S.c) ≠ 0 := by
  obtain ⟨h, hn⟩ := exists_untiltFieldNorm_eval_boundaryMonomial hC hN S
  exact ne_zero_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact fun h0 => tiltUniformizer_ne_zero S (V.eq_zero _ h0))

theorem var_ne_zero (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (j : Fin l) : X'.v j ≠ 0 := by
  obtain ⟨h, hn⟩ := exists_untiltFieldNorm_eval_var hC hN S j
  exact ne_zero_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact v_varTilt_ne_zero hC hN S j)

theorem toExtensionField_boundaryMonomial_eq_prod (S : PolydiscData V F₀ N X' P) :
    toExtensionField (K' := K') S.c (boundaryMonomial S.c) = ∏ i, toExtensionField (K' := K') S.c (S.c.xA i) ^ (S.c.C.α i) := by
  rw [← chartAlgebraMap_apply, boundaryMonomial, map_prod]
  simp [chartAlgebraMap_apply, map_pow]

theorem inv_coordinate_mem_laurentSubalgebra (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n)
    (hi : i ∈ S.c.C.xs) : (toExtensionField (K' := K') S.c (S.c.xA i))⁻¹ ∈ laurentSubalgebra (k := k) S.c X'.v := by
  classical
  set R := toExtensionField (K' := K') S.c (S.c.xA i) ^ (S.c.C.α i - 1) *
    ∏ j ∈ Finset.univ.erase i, toExtensionField (K' := K') S.c (S.c.xA j) ^ (S.c.C.α j) with hR
  have hpi : toExtensionField (K' := K') S.c (boundaryMonomial S.c) = toExtensionField (K' := K') S.c (S.c.xA i) * R := by
    rw [toExtensionField_boundaryMonomial_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hR, ← mul_assoc, ← pow_succ']
    congr 2
    have := S.c.C.α_pos i hi; omega
  have hne := toExtensionField_boundaryMonomial_ne_zero hC hN S
  rw [hpi] at hne
  have hx : toExtensionField (K' := K') S.c (S.c.xA i) ≠ 0 := left_ne_zero_of_mul hne
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hne
  have heq : (toExtensionField (K' := K') S.c (S.c.xA i))⁻¹ = (toExtensionField (K' := K') S.c (boundaryMonomial S.c))⁻¹ * R := by
    rw [hpi]; field_simp
  rw [heq]
  refine mul_mem (inv_boundaryMonomial_mem_laurentSubalgebra S.c X'.v) (mul_mem (pow_mem (toExtensionField_mem_laurentSubalgebra S.c X'.v _) _) (prod_mem fun j _ => ?_))
  exact pow_mem (toExtensionField_mem_laurentSubalgebra S.c X'.v _) _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
