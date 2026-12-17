import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianInvertibleMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CommonChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace JacobianComposition
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries
universe u w w' w''

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem jacobianDet_rfl {n : ℕ} (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet rfl E = jacobianDet E := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet jacobianDet
  rfl

theorem jacobianDet_subst {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
    (E : Fin n → MvPowerSeries (Fin n') (WittVector p O)) (Θ : Fin n' → MvPowerSeries (Fin n'') (WittVector p O))
    (hE : ∀ i, constantCoeff (E i) = 0) (hΘ : ∀ k, constantCoeff (Θ k) = 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet (h.trans h') (fun i => subst Θ (E i)) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h E * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h' Θ := by
  subst h; subst h'
  rw [jacobianDet_rfl, jacobianDet_rfl, jacobianDet_rfl]
  exact jacDetSubstEqMul _ E Θ hE hΘ

theorem subst_algebraMap_add_mul {σ τ : Type} [Finite σ] {E : σ → MvPowerSeries τ (WittVector p O)} (hE : ∀ i, constantCoeff (E i) = 0)
    (a b : WittVector p O) (f : MvPowerSeries σ (WittVector p O)) :
    subst E (algebraMap _ _ a + algebraMap _ _ b * f) = algebraMap _ _ a + algebraMap _ _ b * subst E f := by
  have ha : HasSubst E := hasSubst_of_constantCoeff_zero hE
  rw [← coe_substAlgHom ha, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]

variable {n n' n'' : ℕ} {S : Type w} {S' : Type w'} {S'' : Type w''} [CommRing S] [CommRing S'] [CommRing S'']

theorem map_coord_pow_eq_prod_mul_unit_pow {C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S'} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''} (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C' C'')
    (l : Fin n') (e : ℕ) (he : e ≠ 0 → l ∈ C'.xs) :
    M.Φ (C'.coord l) ^ e = (∏ m, C''.coord m ^ (e * M.a l m)) * M.u l ^ e := by
  by_cases h0 : e = 0
  · subst h0; simp
  rw [M.hx l (he h0), mul_pow, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun m _ => by rw [← pow_mul, mul_comm]

noncomputable def comp {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S'} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C' C'') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C'' where
  Φ := M.Φ.comp L.Φ
  a := fun i m => ∑ l, L.a i l * M.a l m
  a_zero := fun i m hm => Finset.sum_eq_zero fun l _ => by
    by_cases hl : l ∈ C'.xs
    · rw [M.a_zero l m hm, mul_zero]
    · rw [L.a_zero i l hl, zero_mul]
  u := fun i => (∏ l, M.u l ^ L.a i l) * M.Φ (L.u i)
  u_unit := fun i => (IsUnit.mul (isUnit_iff_exists_inv.mpr (by
      refine ⟨∏ l, (M.u_unit l).unit⁻¹.1 ^ L.a i l, ?_⟩
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun l _ => by rw [← mul_pow, IsUnit.mul_val_inv, one_pow])))
    ((L.u_unit i).map M.Φ)
  hx := fun i hi => by
    rw [RingHom.comp_apply, L.hx i hi, map_mul, map_prod]
    simp only [map_pow]
    rw [Finset.prod_congr rfl fun l _ => map_coord_pow_eq_prod_mul_unit_pow M l (L.a i l) fun h => by
      by_contra hl; exact h (L.a_zero i l hl)]
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum]
    ring
  v := M.Φ L.v * M.v
  v_unit := (L.v_unit.map M.Φ).mul M.v_unit
  map_equation_eq_unit_mul := by rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, M.map_equation_eq_unit_mul]; ring
  wπ := M.Φ L.wπ * M.wπ
  wπ_unit := (L.wπ_unit.map M.Φ).mul M.wπ_unit
  hπ := by rw [RingHom.comp_apply, L.hπ, map_mul, M.hπ]; ring

theorem comp_Φ {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {C' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n' S'} {C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S''}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C C') (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C' C'') : (comp L M).Φ = M.Φ.comp L.Φ := rfl

end JacobianComposition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames MvPowerSeries
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem jacobianNorm_comp : JacobianNormMulOfLogLiftComp Vp t F := by
  intro _hAC U U' U'' c c' c'' h h' L M _hA _hL _hA' _hM
  refine ⟨JacobianComposition.comp L M, rfl, ?_⟩
  intro D D' D'' P j'' τ'' hD hD' hD'' hP
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c''.C j'' τ'' := hP.2.1
  have hξ : IsDistinguished Vp (j'' (c''.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c''.n c''.S c''.C j'' τ'' hlift
  obtain ⟨-, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  obtain ⟨J'', hJ''⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c''.n c''.S c''.C j'').1
  obtain ⟨JM, hJM⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c'.n c'.S c'.C (j''.comp M.Φ)).1
  obtain ⟨JL, hJL⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c.n c.S c.C ((j''.comp M.Φ).comp L.Φ)).1
  obtain ⟨⟨τ', hτ', -⟩, EM, hEM0, hEM, hEMs⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c'.n c'.S c''.n c''.S c'.C c''.C M j'' τ'' J'' JM hlift hJ'' hJM
  obtain ⟨-, EL, hEL0, hEL, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.logLiftFormalExpansionFunctorial Vp c.n c.S c'.n c'.S c.C c'.C L (j''.comp M.Φ) τ' JM JL hτ' hJM hJL
  have e1 := hD (j''.comp M.Φ) τ' JM EL hτ' hJM hEL0 hEL
  have e2 := hD' j'' τ'' J'' EM hlift hJ'' hEM0 hEM
  have hEN0 : ∀ i, constantCoeff (subst EM (EL i)) = 0 := by
    intro i; rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.constantCoeff_subst_of_constantCoeff_eq_zero hEM0, hEL0]
  have hEN : ∀ i, J'' ((JacobianComposition.comp L M).Φ (c.C.coord i)) =
      algebraMap (WittVector p O) _ (j'' ((JacobianComposition.comp L M).Φ (c.C.coord i))) +
        algebraMap (WittVector p O) _ (j'' ((JacobianComposition.comp L M).Φ (c.C.logFactor i))) * subst EM (EL i) := by
    intro i
    rw [JacobianComposition.comp_Φ, RingHom.comp_apply, ← hEMs, hEL i, JacobianComposition.subst_algebraMap_add_mul hEM0]
    rfl
  have e3 := hD'' j'' τ'' J'' (fun i => subst EM (EL i)) hlift hJ'' hEN0 hEN
  rw [JacobianComposition.jacobianDet_subst h h' EL EM hEL0 hEM0, e1, e2, RingHom.comp_apply] at e3
  rw [← e3, hmul, NNReal.coe_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
