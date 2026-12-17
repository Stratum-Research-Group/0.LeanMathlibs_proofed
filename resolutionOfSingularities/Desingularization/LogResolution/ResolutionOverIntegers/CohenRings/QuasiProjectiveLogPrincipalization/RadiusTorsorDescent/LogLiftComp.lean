import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianDeterminant
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetLowerBound (hasSubst_of_constantCoeff_eq_zero)
universe u w₁ w₂ w₃

section
variable {p : ℕ} [Fact p.Prime]
variable {n₁ n₂ n₃ : ℕ} {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃} [CommRing S₁] [CommRing S₂] [CommRing S₃]
  {C₁ : StrictLogChart p n₁ S₁} {C₂ : StrictLogChart p n₂ S₂} {C₃ : StrictLogChart p n₃ S₃}

theorem logLift_comp_coord_eq_of_mem_logCoords (L₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₁ C₂) (L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₂ C₃) (i : Fin n₁)
    (hi : i ∈ C₁.xs) :
    L₂.Φ (L₁.Φ (C₁.coord i)) = (∏ m, C₃.coord m ^ (∑ l, L₁.a i l * L₂.a l m)) *
      (L₂.Φ (L₁.u i) * ∏ l, L₂.u l ^ L₁.a i l) := by
  have key : ∀ l, L₂.Φ (C₂.coord l) ^ L₁.a i l =
      (∏ m, C₃.coord m ^ (L₁.a i l * L₂.a l m)) * L₂.u l ^ L₁.a i l := by
    intro l
    by_cases hl : l ∈ C₂.xs
    · rw [L₂.hx l hl, mul_pow, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun m _ => by rw [← pow_mul, mul_comm]
    · rw [L₁.a_zero i l hl]; simp
  rw [L₁.hx i hi, map_mul, map_prod]
  simp_rw [map_pow, key, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  ring

noncomputable def logLiftComp (L₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₁ C₂) (L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₂ C₃) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p C₁ C₃ where
  Φ := L₂.Φ.comp L₁.Φ
  a i m := ∑ l, L₁.a i l * L₂.a l m
  a_zero i m hm := Finset.sum_eq_zero fun l _ => by rw [L₂.a_zero l m hm, mul_zero]
  u i := L₂.Φ (L₁.u i) * ∏ l, L₂.u l ^ L₁.a i l
  u_unit i := ((L₁.u_unit i).map L₂.Φ).mul (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    fun l _ => (L₂.u_unit l).pow _)
  hx i hi := logLift_comp_coord_eq_of_mem_logCoords L₁ L₂ i hi
  v := L₂.Φ L₁.v * L₂.v
  v_unit := ((L₁.v_unit).map L₂.Φ).mul L₂.v_unit
  map_equation_eq_unit_mul := by
    show L₂.Φ (L₁.Φ (C₁.definingEquation p)) = _
    rw [L₁.map_equation_eq_unit_mul, map_mul, L₂.map_equation_eq_unit_mul]; ring
  wπ := L₂.wπ * L₂.Φ L₁.wπ
  wπ_unit := L₂.wπ_unit.mul ((L₁.wπ_unit).map L₂.Φ)
  hπ := by
    show L₂.Φ (L₁.Φ _) = _
    rw [L₁.hπ, map_mul, L₂.hπ]; ring

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem subst_algebraMap {n n' : ℕ} (E₂ : Fin n → MvPowerSeries (Fin n') (WittVector p O))
    (hE₂ : ∀ l, constantCoeff (E₂ l) = 0) (x : WittVector p O) :
    subst E₂ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) =
      algebraMap (WittVector p O) _ x := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero E₂ hE₂)]
  exact (substAlgHom (hasSubst_of_constantCoeff_eq_zero E₂ hE₂)).commutes x

theorem isJacobianNormAt_mul_of_liesOver (hT : JacobianNormsReadOnTowerCharts Vp t F) (hAC : MonicPolynomialsHaveRoots Vp) (V W W₂ : PointSpace Λ K) (hV : IsSncInvariantOpen F V)
    (hW : IsSncInvariantOpen F W) (hW₂ : IsSncInvariantOpen F W₂) (hWV : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V) (hW₂W : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W₂ W)
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W₂) (a b : ℝ)
    (ha : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a) (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) W W₂ P b) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W₂ P (a * b) := by
  obtain ⟨c, c₁, c₂, h₁, h₂, L₁, L₂, j₂, τ₂, J₂, J₁, E₁, E₂, hA1, hA2, hσ1, hσ2, hlift, hJ2, hE1, hE2,
    heq1, hsub, rfl, rfl⟩ := hT hAC V W W₂ hV hW hW₂ hWV hW₂W P hP a b ha hb
  have hD : IsDistinguished Vp (j₂ (c₂.C.definingEquation p)) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c₂.n c₂.S c₂.C j₂ τ₂ hlift.2.1
  have hspan : Ideal.span {j₂ (L₂.Φ (c₁.C.definingEquation p))} = Ideal.span {j₂ (c₂.C.definingEquation p)} := by
    rw [L₂.map_equation_eq_unit_mul, map_mul]
    exact Ideal.span_singleton_mul_left_unit (L₂.v_unit.map j₂) _
  refine ⟨c, c₂, h₁.trans h₂, logLiftComp L₁ L₂, j₂, τ₂, J₂, fun i => subst E₂ (E₁ i), hA1.trans hA2, ?_, hlift,
    hJ2, ?_, ?_, ?_⟩
  · intro x hx hx' s hs
    exact hσ2 x (hA1 hx) hx' (L₁.Φ s) (hσ1 x hx (hA1 hx) s hs)
  · intro i
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero E₂ hE2) hE2 (hE1 i)
  · intro i
    show J₂ (L₂.Φ (L₁.Φ (c.C.coord i))) = _ + algebraMap _ _ (j₂ (L₂.Φ (L₁.Φ (c.C.logFactor i)))) * subst E₂ (E₁ i)
    rw [← hsub, heq1 i, subst_add (hasSubst_of_constantCoeff_eq_zero E₂ hE2), subst_mul (hasSubst_of_constantCoeff_eq_zero E₂ hE2), subst_algebraMap E₂ hE2,
      subst_algebraMap E₂ hE2]
    rfl
  · obtain ⟨-, Nmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
    rw [jacobianDet_subst h₁ h₂ E₁ E₂ hE1 hE2, Nmul, LogCoordinateNorm.untiltNorm_eq_of_span_eq Vp hspan]
    push_cast; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant
