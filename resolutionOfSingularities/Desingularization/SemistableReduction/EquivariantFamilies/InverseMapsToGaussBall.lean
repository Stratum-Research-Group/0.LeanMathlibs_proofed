import Desingularization.SemistableReduction.EquivariantFamilies.PointRestriction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

open Desingularization.SemistableReduction.EquivariantActions.LocalHenselizationBoundary in
theorem thetaInvMapsToBall_of_henselianValuesMemHenselization (hL : HenselianValuesMemHenselization k Ω) : ThetaInvMapsToBall (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨HA, hA⟩ := thetaCommutesWithPoint_of_henselianValuesMemHenselization hL Z j hj D H₀ hc
  obtain ⟨-, hΘ, hΘi, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, hGa, -, -⟩ := hc
  have := hcs
  have := hΩ
  have := hk
  refine ⟨HA, fun c ϑ C' S hG hn hϑS π hπ P hPsi _ => ?_⟩
  have hA' := hA c ϑ C' S hG hn hϑS
  obtain ⟨hTh, -, -, hC2, hvl, hx2, hvm, hS⟩ := hG
  obtain ⟨Q₁, hQpt, hQ1, hQa'⟩ :=
    exists_isRestrictionOfPoint_agreeing hL hB Z j hj c ϑ hTh C' S hS hC2 hx2 hGa π hπ P.1 hPsi.2.1
  have hQa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q₁ f - a i‖ < 1 := fun i f hf => by
    rw [hQa' i f hf]
    exact hPsi.2.1 i f hf
  have hΘQ := hA' (Q₁, P.2) π hπ hQ1 hQa hPsi.2.2 hQpt
  rw [hΘ] at hΘQ
  have hq : ∀ i, ‖P.2 i‖ = ‖parameterAndGaussVariables Z i‖ := fun i => by
    have hvS : parameterAndGaussVariables Z i ∈ S := mem_of_coe_eq_localHenselization C' S hS (hvl i)
    rw [hPsi.2.2 i ⟨parameterAndGaussVariables Z i, hvS⟩ rfl]
    obtain ⟨e, he, he1⟩ := hvm i
    rw [norm_map_eq_of_div_monomial_norm_one C' S hS π hπ ⟨parameterAndGaussVariables Z i, hvS⟩ e he he1]
  have hsρ := nnnorm_specializedParam_le_radius hB Z hj c P (hq 0) (hq j.succ)
  have hlc : specializedParam Z j c (Q₁, P.2) = specializedParam Z j c P := rfl
  rw [hlc] at hΘQ
  set s := specializedParam Z j c P with hs
  have hlev : ∀ l ≤ 6, Q₁ ∈ X.Lev l := by
    obtain ⟨h, π₂, hπ₂, hcomp⟩ := hQpt
    have h6 : Q₁ ∈ X.Lev 6 := by
      rw [← hcomp]
      exact X.lev_top h π₂ hπ₂
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self => exact h6
    | of_succ m _ ih => exact X.lev_anti m ih
  have hP1 : X.mΘ true s Q₁ = P.1 := by
    refine productChartRing_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
      (fun f hf => apply_ne_zero_of_norm_eq_one X.C₁ P.1 f hf)
    · have hfF : (f : Ω) ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := base_le_adjoinTuple_gaussVariables Z (MonomialElements.mem_of_mem_localRing X.C₁ hf)
      let fF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, hfF⟩
      have hz := hϑS fF hf
      exact (hΘQ.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).trans (hPsi.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).symm
    · rw [(X.moves_apply_coordinate_eq Q₁ (hlev 1 (by norm_num)) i f hf).1 true s hsρ]
      exact hQa' i f hf
  rw [hΘi]
  have e : actParameter Z false s P = (Q₁, P.2) := by
    refine Prod.ext ?_ rfl
    show X.mΘ false s P.1 = Q₁
    rw [← hP1]
    exact (X.m_inv Q₁ (hlev 2 (by norm_num)) true).1 s hsρ
  rw [e]
  exact ⟨π, hπ, hQ1, hQa, hPsi.2.2⟩

end Desingularization.SemistableReduction.EquivariantActions
