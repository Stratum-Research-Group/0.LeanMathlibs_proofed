import Desingularization.LogResolution.HahnFieldEmbeddings.SecondChartRestriction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

open Desingularization.LogResolution.AdditiveWords.LocalHenselizationCharts in
theorem inverseDynamicsMapsIntoBall_of_henselianFunctionValues (hL : HenselianFunctionValuesMemHenselization k Ω) : InverseDynamicsMapsIntoBall (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨HA, hA⟩ := henselianCommutesWithPoint_of_henselianFunctionValues hL Z j hj D H₀ hc
  obtain ⟨-, hΘ, hΘi, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, hGa, -, -⟩ := hc
  have := hcs
  have := hΩ
  have := hk
  refine ⟨HA, fun c ϑ C' S hG hn hϑS π hπ P hPsi _ => ?_⟩
  have hA' := hA c ϑ C' S hG hn hϑS
  obtain ⟨hTh, -, -, hC2, hvl, hx2, hvm, hS⟩ := hG
  obtain ⟨Q₁, hQpt, hQ1, hQa'⟩ :=
    exists_isRestrictionSecondChart_agreeing hL hB Z j hj c ϑ hTh C' S hS hC2 hx2 hGa π hπ P.1 hPsi.2.1
  have hQa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q₁ f - a i‖ < 1 := fun i f hf => by
    rw [hQa' i f hf]
    exact hPsi.2.1 i f hf
  have hΘQ := hA' (Q₁, P.2) π hπ hQ1 hQa hPsi.2.2 hQpt
  rw [hΘ] at hΘQ
  have hq : ∀ i, ‖P.2 i‖ = ‖allGaussVars Z i‖ := fun i => by
    have hvS : allGaussVars Z i ∈ S := mem_of_coe_eq_localHenselization C' S hS (hvl i)
    rw [hPsi.2.2 i ⟨allGaussVars Z i, hvS⟩ rfl]
    obtain ⟨e, he, he1⟩ := hvm i
    rw [norm_apply_eq_of_isInUnitBall C' S hS π hπ ⟨allGaussVars Z i, hvS⟩ e he he1]
  have hsρ := nnnorm_specializedParameter_le_radius hB Z hj c P (hq 0) (hq j.succ)
  have hlc : specializedParameter Z j c (Q₁, P.2) = specializedParameter Z j c P := rfl
  rw [hlc] at hΘQ
  set s := specializedParameter Z j c P with hs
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
    refine centerSubalgebraAdjoin_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
      (fun f hf => apply_ne_zero_of_norm_eq_one X.C₁ P.1 f hf)
    · have hfF : (f : Ω) ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_adjoinTuple_gaussVars Z (MonomialElements.mem_of_mem_centerRing X.C₁ hf)
      let fF : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, hfF⟩
      have hz := hϑS fF hf
      exact (hΘQ.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).trans
        (hPsi.1 fF f ⟨ϑ fF, hz⟩ hf rfl rfl).symm
    · rw [(X.moves_apply_eq_of_mem_pointLevel_one Q₁ (hlev 1 (by norm_num)) i f hf).1 true s hsρ]
      exact hQa' i f hf
  rw [hΘi]
  have e : thetaMap Z false s P = (Q₁, P.2) := by
    refine Prod.ext ?_ rfl
    show X.mΘ false s P.1 = Q₁
    rw [← hP1]
    exact (X.m_inv Q₁ (hlev 2 (by norm_num)) true).1 s hsρ
  rw [e]
  exact ⟨π, hπ, hQ1, hQa, hPsi.2.2⟩

end Desingularization.LogResolution.AdditiveWords
