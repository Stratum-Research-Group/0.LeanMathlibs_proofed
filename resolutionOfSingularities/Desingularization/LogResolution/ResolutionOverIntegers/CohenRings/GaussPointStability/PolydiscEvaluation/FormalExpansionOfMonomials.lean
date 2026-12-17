import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentMonomialNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k} {P : UntiltPoint V k K' t}

theorem toQuotient_boundaryMonomial {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) :
    c.fch.ι (boundaryMonomial c) = Ideal.Quotient.mk _ c.C.monomial := by
  rw [boundaryMonomial, map_prod, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ c.C.xs
  · rw [map_pow, map_pow, c.hx i]
  · rw [c.C.α_zero i h, pow_zero, pow_zero, map_one, map_one]

theorem isLift (S : PolydiscData V F₀ N X' P) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C S.j S.τ := S.lift.2.1

open Classical in
noncomputable def coordinateLiftUnit (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) : WittVector p O :=
  if h : i ∈ S.c.C.xs then Classical.choose ((isLift S).1 i h) else 1

theorem isUnit_coordinateLiftUnit_and_liftHom_coord_eq (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) (h : i ∈ S.c.C.xs) :
    IsUnit (coordinateLiftUnit S i) ∧ S.j (S.c.C.coord i) = WittVector.teichmuller p (S.τ i) * coordinateLiftUnit S i := by
  unfold coordinateLiftUnit; rw [dif_pos h]; exact Classical.choose_spec ((isLift S).1 i h)

theorem isUnit_coordinateLiftUnit (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) : IsUnit (coordinateLiftUnit S i) := by
  by_cases h : i ∈ S.c.C.xs
  · exact (isUnit_coordinateLiftUnit_and_liftHom_coord_eq S i h).1
  · unfold coordinateLiftUnit; rw [dif_neg h]; exact isUnit_one

noncomputable def coordinateUnitFactor (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) : MvPowerSeries (Fin S.c.n) (WittVector p O) :=
  algebraMap (WittVector p O) _ (coordinateLiftUnit S i) * (1 + MvPowerSeries.X i)

theorem isUnit_coordinateUnitFactor (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) : IsUnit (coordinateUnitFactor S i) := by
  refine ((isUnit_coordinateLiftUnit S i).map _).mul ?_
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem formalExpansion_coord_eq (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) (h : i ∈ S.c.C.xs) :
    S.J (S.c.C.coord i) = algebraMap (WittVector p O) _ (WittVector.teichmuller p (S.τ i)) * coordinateUnitFactor S i := by
  rw [S.isFormalExpansionMap.2 i, coordinateUnitFactor]
  have hν : S.c.C.logFactor i = S.c.C.coord i := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, h]
  rw [hν, (isUnit_coordinateLiftUnit_and_liftHom_coord_eq S i h).2, map_mul]
  ring

noncomputable def monomialUnitFactor (S : PolydiscData V F₀ N X' P) : MvPowerSeries (Fin S.c.n) (WittVector p O) :=
  ∏ i, coordinateUnitFactor S i ^ (S.c.C.α i)

theorem isUnit_monomialUnitFactor (S : PolydiscData V F₀ N X' P) : IsUnit (monomialUnitFactor S) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one (fun i _ => (isUnit_coordinateUnitFactor S i).pow _)

theorem formalExpansion_monomial_eq (S : PolydiscData V F₀ N X' P) :
    S.J S.c.C.monomial = algebraMap (WittVector p O) _ (WittVector.teichmuller p S.tiltUniformizer) * monomialUnitFactor S := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, PolydiscData.tiltUniformizer, map_prod, map_prod, monomialUnitFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S.c.C.xs
  · rw [map_pow, formalExpansion_coord_eq S i h, map_pow, map_pow, mul_pow]
  · rw [S.c.C.α_zero i h]; simp

theorem coordinateTilt_ne_zero (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) (h : i ∈ S.c.C.xs) : S.τ i ≠ 0 := by
  intro h0
  apply (isLift S).2.1
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h0]; exact zero_pow (by have := S.c.C.α_pos i h; omega)

theorem v_coordinateTilt_ne_zero (S : PolydiscData V F₀ N X' P) (i : Fin S.c.n) (h : i ∈ S.c.C.xs) : V.v (S.τ i) ≠ 0 :=
  fun h0 => coordinateTilt_ne_zero S i h (V.eq_zero _ h0)

theorem tiltUniformizer_ne_zero (S : PolydiscData V F₀ N X' P) : S.tiltUniformizer ≠ 0 := (isLift S).2.1

theorem v_tiltUniformizer_lt_one (S : PolydiscData V F₀ N X' P) : V.v S.tiltUniformizer < 1 := (isLift S).2.2

theorem v_coe_unit (u : Oˣ) : V.v (u : O) = 1 := by
  have h := congrArg V.v u.mul_inv
  rw [map_mul, map_one] at h
  have h1 := V.le_one (u : O)
  have h2 := V.le_one ((u⁻¹ : Oˣ) : O)
  by_contra hne
  have hlt : V.v (u : O) < 1 := lt_of_le_of_ne h1 hne
  have : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) < 1 :=
    lt_of_lt_of_le (mul_lt_of_lt_of_le_one hlt h2) le_rfl
  rw [h] at this; exact lt_irrefl _ this

theorem untiltNorm_teichmuller_mul_unit (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O) (u : WittVector p O)
    (hu : IsUnit u) : untiltNorm V ξ (WittVector.teichmuller p c * u) = V.v c := by
  obtain ⟨hT, hM, -, -, -, -, -, -, -, hU, -⟩ := hN ξ hξ
  rw [hM, hT, hU u hu, mul_one]

theorem untiltNorm_map_formalExpansion_coord (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (S : PolydiscData V F₀ N X' P)
    (ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (i : Fin S.c.n)
    (h : i ∈ S.c.C.xs) : untiltNorm V ξ (ψ (S.J (S.c.C.coord i))) = V.v (S.τ i) := by
  rw [formalExpansion_coord_eq S i h, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact untiltNorm_teichmuller_mul_unit hN hξ _ _ ((isUnit_coordinateUnitFactor S i).map ψ)

theorem map_formalExpansion_monomial (S : PolydiscData V F₀ N X' P)
    (ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    ψ (S.J S.c.C.monomial) = WittVector.teichmuller p S.tiltUniformizer * ψ (monomialUnitFactor S) := by
  rw [formalExpansion_monomial_eq, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem untiltNorm_map_formalExpansion_monomial (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (S : PolydiscData V F₀ N X' P)
    (ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    untiltNorm V ξ (ψ (S.J S.c.C.monomial)) = V.v S.tiltUniformizer := by
  rw [map_formalExpansion_monomial]; exact untiltNorm_teichmuller_mul_unit hN hξ _ _ ((isUnit_monomialUnitFactor S).map ψ)

theorem liftHom_monomial_eq (S : PolydiscData V F₀ N X' P) :
    S.j S.c.C.monomial = WittVector.teichmuller p S.tiltUniformizer * MvPowerSeries.constantCoeff (monomialUnitFactor S) := by
  rw [← S.isFormalExpansionMap.1, formalExpansion_monomial_eq, map_mul, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
